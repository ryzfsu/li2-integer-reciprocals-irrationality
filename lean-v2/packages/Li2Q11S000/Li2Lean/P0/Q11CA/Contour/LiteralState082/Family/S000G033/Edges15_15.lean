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
def q11EdgeS000G033082E2U : Rat := ((506224790935384036361 : Rat) / 1250825601834534445000)
def q11EdgeS000G033082E2LogArgument : Rat := ((261675462183175879407967473858996570122321 : Rat) / 1564564686204725299141100629891458025000000)
def q11EdgeS000G033082E2AtanArgument : Rat := ((506224790935384036361 : Rat) / 73565774825000000000)
theorem q11EdgeS000G033082E2U_exact : q11EdgeS000G033082X - 2 = q11EdgeS000G033082E2U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 1 - (2 : Int) * 1250825601834534445000) * (1250825601834534445000 : Int) = (506224790935384036361 : Int) * 1250825601834534445000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082X - (2 : Rat)) = N3.frac (506224790935384036361) (1250825601834534445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082E2U = N3.frac (506224790935384036361) (1250825601834534445000) := rfl
  have hInt9 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (506224790935384036361 : Int) * 1250825601834534445000 = (506224790935384036361 : Int) * 1250825601834534445000 := rfl
  have hBridge12 : (q11EdgeS000G033082X - (2 : Rat)) = q11EdgeS000G033082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082E2LogArgument_exact : q11EdgeS000G033082E2U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082E2LogArgument := by
  have hBridge1 : q11EdgeS000G033082E2U = N3.frac (506224790935384036361) (1250825601834534445000) := rfl
  have hInt2 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (506224790935384036361 : Int) * (506224790935384036361 : Int) * (1564564686204725299141100629891458025000000 : Int) = (256263538957573275627342473858996570122321 : Int) * 1250825601834534445000 * 1250825601834534445000 := rfl
  have hBridge6 : (q11EdgeS000G033082E2U * q11EdgeS000G033082E2U) = N3.frac (256263538957573275627342473858996570122321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2U ^ 2) = (q11EdgeS000G033082E2U * q11EdgeS000G033082E2U) := pow_two q11EdgeS000G033082E2U
  have hBridge8 : (q11EdgeS000G033082E2U ^ 2) = N3.frac (256263538957573275627342473858996570122321) (1564564686204725299141100629891458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((256263538957573275627342473858996570122321 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 1564564686204725299141100629891458025000000) * (1564564686204725299141100629891458025000000 : Int) = (261675462183175879407967473858996570122321 : Int) * 1564564686204725299141100629891458025000000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082E2U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (261675462183175879407967473858996570122321) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082E2LogArgument = N3.frac (261675462183175879407967473858996570122321) (1564564686204725299141100629891458025000000) := rfl
  have hInt23 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261675462183175879407967473858996570122321 : Int) * 1564564686204725299141100629891458025000000 = (261675462183175879407967473858996570122321 : Int) * 1564564686204725299141100629891458025000000 := rfl
  have hBridge26 : ((q11EdgeS000G033082E2U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082E2AtanArgument_exact : q11EdgeS000G033082E2U / q11EdgeS000G033082Y = q11EdgeS000G033082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G033082E2U = N3.frac (506224790935384036361) (1250825601834534445000) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (506224790935384036361 : Int) * 250165120366906889 * (73565774825000000000 : Int) = (506224790935384036361 : Int) * 1250825601834534445000 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082E2U / q11EdgeS000G033082Y) = N3.frac (506224790935384036361) (73565774825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082E2AtanArgument = N3.frac (506224790935384036361) (73565774825000000000) := rfl
  have hInt10 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (506224790935384036361 : Int) * 73565774825000000000 = (506224790935384036361 : Int) * 73565774825000000000 := rfl
  have hBridge13 : (q11EdgeS000G033082E2U / q11EdgeS000G033082Y) = q11EdgeS000G033082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082E2LogK : Int := -2
def q11EdgeS000G033082E2LogDown : Rat := ((735578952819 : Rat) / 1099511627776)
def q11EdgeS000G033082E2LogUp : Rat := ((183894738205 : Rat) / 274877906944)
def q11EdgeS000G033082E2LogY : Rat := ((-363932674957 : Rat) / 1835090580595)
theorem q11EdgeS000G033082E2LogK_exact : logRed q11EdgeS000G033082E2LogArgument = q11EdgeS000G033082E2LogK := by
  have hBridge1 : q11EdgeS000G033082E2LogArgument = N3.frac (261675462183175879407967473858996570122321) (1564564686204725299141100629891458025000000) := rfl
  have hInt2 : (1564564686204725299141100629891458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-529003536995612436696285965456878188547919 : Int) * 261675462183175879407967473858996570122321 + (88476524020016313724711240541698248675008 : Int) * 1564564686204725299141100629891458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082E2LogArgument.num = (261675462183175879407967473858996570122321 : Int) ∧ q11EdgeS000G033082E2LogArgument.den = (1564564686204725299141100629891458025000000 : Nat) := N3.canonical hInt2 (-529003536995612436696285965456878188547919) (88476524020016313724711240541698248675008) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 261675462183175879407967473858996570122321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (261675462183175879407967473858996570122321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 261675462183175879407967473858996570122321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564564686204725299141100629891458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564564686204725299141100629891458025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564564686204725299141100629891458025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195570585775590662392637578736432253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261675462183175879407967473858996570122321 : Int) * 8 * (195570585775590662392637578736432253125000 : Int) = (261675462183175879407967473858996570122321 : Int) * 1564564686204725299141100629891458025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G033082E2LogArgument / pow2z (-3 : Int)) = N3.frac (261675462183175879407967473858996570122321) (195570585775590662392637578736432253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (195570585775590662392637578736432253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195570585775590662392637578736432253124999 rfl
  have hInt42 : (4 : Int) * 195570585775590662392637578736432253125000 < (261675462183175879407967473858996570122321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744043447164988653352106631260697866962 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G033082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G033082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 261675462183175879407967473858996570122321 : Int) - (Nat.log2 1564564686204725299141100629891458025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G033082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G033082E2LogDown_exact : rdn (q11EdgeS000G033082E2LogArgument / pow2z q11EdgeS000G033082E2LogK) = q11EdgeS000G033082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G033082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G033082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G033082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G033082E2LogArgument = N3.frac (261675462183175879407967473858996570122321) (1564564686204725299141100629891458025000000) := rfl
  have hInt11 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (261675462183175879407967473858996570122321 : Int) * 4 * (391141171551181324785275157472864506250000 : Int) = (261675462183175879407967473858996570122321 : Int) * 1564564686204725299141100629891458025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082E2LogArgument / pow2z q11EdgeS000G033082E2LogK) = N3.frac (261675462183175879407967473858996570122321) (391141171551181324785275157472864506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (391141171551181324785275157472864506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (735578952819 : Int) * 391141171551181324785275157472864506250000 ≤ (261675462183175879407967473858996570122321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46049101212766001703051201545609522438096 rfl
  have hInt19 : (261675462183175879407967473858996570122321 : Int) * 1099511627776 < ((735578952819 : Int)+1) * 391141171551181324785275157472864506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345092070338415323082223955927254983811903 rfl
  have hBridge20 : (rdn (q11EdgeS000G033082E2LogArgument / pow2z q11EdgeS000G033082E2LogK)) = N3.frac (735578952819) 1099511627776 := root129_rdn_cert (735578952819 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G033082E2LogDown = N3.frac (735578952819) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (735578952819 : Int) * 1099511627776 = (735578952819 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G033082E2LogArgument / pow2z q11EdgeS000G033082E2LogK)) = q11EdgeS000G033082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G033082E2LogUp_exact : rup (q11EdgeS000G033082E2LogArgument / pow2z q11EdgeS000G033082E2LogK) = q11EdgeS000G033082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G033082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G033082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G033082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G033082E2LogArgument = N3.frac (261675462183175879407967473858996570122321) (1564564686204725299141100629891458025000000) := rfl
  have hInt18 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261675462183175879407967473858996570122321 : Int) * 4 * (391141171551181324785275157472864506250000 : Int) = (261675462183175879407967473858996570122321 : Int) * 1564564686204725299141100629891458025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G033082E2LogArgument / pow2z q11EdgeS000G033082E2LogK) = N3.frac (261675462183175879407967473858996570122321) (391141171551181324785275157472864506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (391141171551181324785275157472864506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((735578952820 : Int)-1) * 391141171551181324785275157472864506250000 < (261675462183175879407967473858996570122321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46049101212766001703051201545609522438095 rfl
  have hInt26 : (261675462183175879407967473858996570122321 : Int) * 1099511627776 ≤ (735578952820 : Int) * 391141171551181324785275157472864506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345092070338415323082223955927254983811904 rfl
  have hBridge27 : (rup (q11EdgeS000G033082E2LogArgument / pow2z q11EdgeS000G033082E2LogK)) = N3.frac (735578952820) 1099511627776 := root129_rup_cert (735578952820 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G033082E2LogUp = N3.frac (183894738205) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (735578952820 : Int) * 274877906944 = (183894738205 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G033082E2LogArgument / pow2z q11EdgeS000G033082E2LogK)) = q11EdgeS000G033082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G033082E2LogY_exact : logCoordinate q11EdgeS000G033082E2LogDown = q11EdgeS000G033082E2LogY := by
  have hBridge1 : q11EdgeS000G033082E2LogDown = N3.frac (735578952819) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735578952819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-363932674957 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082E2LogDown - (1 : Rat)) = N3.frac (-363932674957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735578952819 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1835090580595 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082E2LogDown + (1 : Rat)) = N3.frac (1835090580595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-363932674957 : Int) * 1099511627776 * (1835090580595 : Int) = (-363932674957 : Int) * 1099511627776 * (1835090580595 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082E2LogDown - (1 : Rat)) / (q11EdgeS000G033082E2LogDown + (1 : Rat))) = N3.frac (-363932674957) (1835090580595) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082E2LogDown = ((q11EdgeS000G033082E2LogDown - (1 : Rat)) / (q11EdgeS000G033082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082E2LogDown = N3.frac (-363932674957) (1835090580595) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt23 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-363932674957 : Int) * 1835090580595 = (-363932674957 : Int) * 1835090580595 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082E2LogDown = q11EdgeS000G033082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082E2LogH0 : Rat := ((304159496313258188664954826987085238327145940770587572804120261073014934295934628061027056827139282791906510624877778137707612 : Rat) / 300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125)
def q11EdgeS000G033082E2LogH1 : Rat := ((30429273876236509213992484454747402109728375409538679432445937496785233621250262299506584907671537063 : Rat) / 89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125)
def q11EdgeS000G033082E2LogH2 : Rat := ((5446471517214395548103297972377843267190595480865348344041361918020370444512 : Rat) / 26465388322725985942164804212030576879535015109278843855078087032362214578125)
def q11EdgeS000G033082E2LogH3 : Rat := ((1158152786009980085943209765359222479391008829997663 : Rat) / 7858927071686514820423659464186925261662755484533125)
def q11EdgeS000G033082E2LogH4 : Rat := ((38235154755985652830660916 : Rat) / 333388186459860924864848475)
def q11EdgeS000G033082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082E2LogP1 : Rat := ((132446991901357414951849 : Rat) / 3367557438988494190554025)
def q11EdgeS000G033082E2LogP2 : Rat := ((17542205663718236664266809361397703222988518801 : Rat) / 11340443104886745772617113223934957087536443700625)
def q11EdgeS000G033082E2LogP3 : Rat := ((2323412371474435467610770464235814688861954769188816864258139246213049 : Rat) / 38189593539287137001680814158774281211450238252927624610502290089988765625)
def q11EdgeS000G033082E2LogP4 : Rat := ((307728979548188180128066769750801519574384793305380434040607622004838047831307723063930477601 : Rat) / 128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625)
def q11EdgeS000G033082E2LogP5 : Rat := ((40757777662031861471053746180147304574490975380823116138973262782178904797659426194597820880760305447901444988034249 : Rat) / 433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625)
def q11EdgeS000G033082E2LogP6 : Rat := ((5398245047920460110601156831820860248962854884005688483371596064659591394378238961985763831047552011834506133118541446552113132487497876401 : Rat) / 1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625)
theorem q11EdgeS000G033082E2LogH6_exact : hsum (q11EdgeS000G033082E2LogY ^ 2) 6 0 = q11EdgeS000G033082E2LogH6 := by
  have hBridge1 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt2 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge6 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge8 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082E2LogH5_exact : hsum (q11EdgeS000G033082E2LogY ^ 2) 5 1 = q11EdgeS000G033082E2LogH5 := by
  have hBridge1 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt2 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge6 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge8 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132446991901357414951849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3367557438988494190554025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH6)) = q11EdgeS000G033082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 5 0 q11EdgeS000G033082E2LogH6 q11EdgeS000G033082E2LogH5 q11EdgeS000G033082E2LogH6_exact hBridge32
theorem q11EdgeS000G033082E2LogH4_exact : hsum (q11EdgeS000G033082E2LogY ^ 2) 4 2 = q11EdgeS000G033082E2LogH4 := by
  have hBridge1 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt2 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge6 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge8 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082E2LogH4 = N3.frac (38235154755985652830660916) (333388186459860924864848475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37043131828873436096094275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132446991901357414951849 : Int) * (1 : Int) * (37043131828873436096094275 : Int) = (132446991901357414951849 : Int) * 3367557438988494190554025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH5) = N3.frac (132446991901357414951849) (37043131828873436096094275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37043131828873436096094275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333388186459860924864848475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37043131828873436096094275 + (132446991901357414951849 : Int) * 9) * (333388186459860924864848475 : Int) = (38235154755985652830660916 : Int) * 9 * 37043131828873436096094275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH5)) = N3.frac (38235154755985652830660916) (333388186459860924864848475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333388186459860924864848475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333388186459860924864848475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38235154755985652830660916 : Int) * 333388186459860924864848475 = (38235154755985652830660916 : Int) * 333388186459860924864848475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH5)) = q11EdgeS000G033082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 4 1 q11EdgeS000G033082E2LogH5 q11EdgeS000G033082E2LogH4 q11EdgeS000G033082E2LogH5_exact hBridge32
theorem q11EdgeS000G033082E2LogH3_exact : hsum (q11EdgeS000G033082E2LogY ^ 2) 3 3 = q11EdgeS000G033082E2LogH3 := by
  have hBridge1 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt2 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge6 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge8 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082E2LogH3 = N3.frac (1158152786009980085943209765359222479391008829997663) (7858927071686514820423659464186925261662755484533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082E2LogH4 = N3.frac (38235154755985652830660916) (333388186459860924864848475) := rfl
  have hInt19 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333388186459860924864848475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1122703867383787831489094209169560751666107926361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132446991901357414951849 : Int) * (38235154755985652830660916 : Int) * (1122703867383787831489094209169560751666107926361875 : Int) = (5064131232313179207730793741380246817842986233684 : Int) * 3367557438988494190554025 * 333388186459860924864848475 := rfl
  have hBridge23 : ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH4) = N3.frac (5064131232313179207730793741380246817842986233684) (1122703867383787831489094209169560751666107926361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1122703867383787831489094209169560751666107926361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7858927071686514820423659464186925261662755484533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1122703867383787831489094209169560751666107926361875 + (5064131232313179207730793741380246817842986233684 : Int) * 7) * (7858927071686514820423659464186925261662755484533125 : Int) = (1158152786009980085943209765359222479391008829997663 : Int) * 7 * 1122703867383787831489094209169560751666107926361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH4)) = N3.frac (1158152786009980085943209765359222479391008829997663) (7858927071686514820423659464186925261662755484533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7858927071686514820423659464186925261662755484533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7858927071686514820423659464186925261662755484533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1158152786009980085943209765359222479391008829997663 : Int) * 7858927071686514820423659464186925261662755484533125 = (1158152786009980085943209765359222479391008829997663 : Int) * 7858927071686514820423659464186925261662755484533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH4)) = q11EdgeS000G033082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 3 2 q11EdgeS000G033082E2LogH4 q11EdgeS000G033082E2LogH3 q11EdgeS000G033082E2LogH4_exact hBridge32
theorem q11EdgeS000G033082E2LogH2_exact : hsum (q11EdgeS000G033082E2LogY ^ 2) 2 4 = q11EdgeS000G033082E2LogH2 := by
  have hBridge1 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt2 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge6 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge8 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082E2LogH2 = N3.frac (5446471517214395548103297972377843267190595480865348344041361918020370444512) (26465388322725985942164804212030576879535015109278843855078087032362214578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082E2LogH3 = N3.frac (1158152786009980085943209765359222479391008829997663) (7858927071686514820423659464186925261662755484533125) := rfl
  have hInt19 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7858927071686514820423659464186925261662755484533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26465388322725985942164804212030576879535015109278843855078087032362214578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132446991901357414951849 : Int) * (1158152786009980085943209765359222479391008829997663 : Int) * (26465388322725985942164804212030576879535015109278843855078087032362214578125 : Int) = (153393852669198359670337129971727891283592459009579573025744511547927528887 : Int) * 3367557438988494190554025 * 7858927071686514820423659464186925261662755484533125 := rfl
  have hBridge23 : ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH3) = N3.frac (153393852669198359670337129971727891283592459009579573025744511547927528887) (26465388322725985942164804212030576879535015109278843855078087032362214578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26465388322725985942164804212030576879535015109278843855078087032362214578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26465388322725985942164804212030576879535015109278843855078087032362214578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26465388322725985942164804212030576879535015109278843855078087032362214578125 + (153393852669198359670337129971727891283592459009579573025744511547927528887 : Int) * 5) * (26465388322725985942164804212030576879535015109278843855078087032362214578125 : Int) = (5446471517214395548103297972377843267190595480865348344041361918020370444512 : Int) * 5 * 26465388322725985942164804212030576879535015109278843855078087032362214578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH3)) = N3.frac (5446471517214395548103297972377843267190595480865348344041361918020370444512) (26465388322725985942164804212030576879535015109278843855078087032362214578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26465388322725985942164804212030576879535015109278843855078087032362214578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26465388322725985942164804212030576879535015109278843855078087032362214578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5446471517214395548103297972377843267190595480865348344041361918020370444512 : Int) * 26465388322725985942164804212030576879535015109278843855078087032362214578125 = (5446471517214395548103297972377843267190595480865348344041361918020370444512 : Int) * 26465388322725985942164804212030576879535015109278843855078087032362214578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH3)) = q11EdgeS000G033082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 2 3 q11EdgeS000G033082E2LogH3 q11EdgeS000G033082E2LogH2 q11EdgeS000G033082E2LogH3_exact hBridge32
theorem q11EdgeS000G033082E2LogH1_exact : hsum (q11EdgeS000G033082E2LogY ^ 2) 1 5 = q11EdgeS000G033082E2LogH1 := by
  have hBridge1 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt2 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge6 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge8 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082E2LogH1 = N3.frac (30429273876236509213992484454747402109728375409538679432445937496785233621250262299506584907671537063) (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082E2LogH2 = N3.frac (5446471517214395548103297972377843267190595480865348344041361918020370444512) (26465388322725985942164804212030576879535015109278843855078087032362214578125) := rfl
  have hInt19 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26465388322725985942164804212030576879535015109278843855078087032362214578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132446991901357414951849 : Int) * (5446471517214395548103297972377843267190595480865348344041361918020370444512 : Int) * (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 : Int) = (721368768931468879595320095618352909129515704860917388120089149044291985473294266885138399206302688 : Int) * 3367557438988494190554025 * 26465388322725985942164804212030576879535015109278843855078087032362214578125 := rfl
  have hBridge23 : ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH2) = N3.frac (721368768931468879595320095618352909129515704860917388120089149044291985473294266885138399206302688) (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 + (721368768931468879595320095618352909129515704860917388120089149044291985473294266885138399206302688 : Int) * 3) * (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 : Int) = (30429273876236509213992484454747402109728375409538679432445937496785233621250262299506584907671537063 : Int) * 3 * 89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH2)) = N3.frac (30429273876236509213992484454747402109728375409538679432445937496785233621250262299506584907671537063) (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30429273876236509213992484454747402109728375409538679432445937496785233621250262299506584907671537063 : Int) * 89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 = (30429273876236509213992484454747402109728375409538679432445937496785233621250262299506584907671537063 : Int) * 89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH2)) = q11EdgeS000G033082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 1 4 q11EdgeS000G033082E2LogH2 q11EdgeS000G033082E2LogH1 q11EdgeS000G033082E2LogH2_exact hBridge32
theorem q11EdgeS000G033082E2LogH0_exact : hsum (q11EdgeS000G033082E2LogY ^ 2) 0 6 = q11EdgeS000G033082E2LogH0 := by
  have hBridge1 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt2 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge6 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge8 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082E2LogH0 = N3.frac (304159496313258188664954826987085238327145940770587572804120261073014934295934628061027056827139282791906510624877778137707612) (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082E2LogH1 = N3.frac (30429273876236509213992484454747402109728375409538679432445937496785233621250262299506584907671537063) (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125) := rfl
  have hInt19 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132446991901357414951849 : Int) * (30429273876236509213992484454747402109728375409538679432445937496785233621250262299506584907671537063 : Int) * (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 : Int) = (4030265790650083689683449569978852536896425874921563441246871623021716762368835550143907665965497668212616179293079963879487 : Int) * 3367557438988494190554025 * 89123715321915121003191493077387147601796579114033286132977545043222824907330904097864339525395703125 := rfl
  have hBridge23 : ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH1) = N3.frac (4030265790650083689683449569978852536896425874921563441246871623021716762368835550143907665965497668212616179293079963879487) (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 + (4030265790650083689683449569978852536896425874921563441246871623021716762368835550143907665965497668212616179293079963879487 : Int) * 1) * (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 : Int) = (304159496313258188664954826987085238327145940770587572804120261073014934295934628061027056827139282791906510624877778137707612 : Int) * 1 * 300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH1)) = N3.frac (304159496313258188664954826987085238327145940770587572804120261073014934295934628061027056827139282791906510624877778137707612) (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304159496313258188664954826987085238327145940770587572804120261073014934295934628061027056827139282791906510624877778137707612 : Int) * 300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 = (304159496313258188664954826987085238327145940770587572804120261073014934295934628061027056827139282791906510624877778137707612 : Int) * 300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082E2LogY ^ 2) * q11EdgeS000G033082E2LogH1)) = q11EdgeS000G033082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 0 5 q11EdgeS000G033082E2LogH1 q11EdgeS000G033082E2LogH0 q11EdgeS000G033082E2LogH1_exact hBridge32
theorem q11EdgeS000G033082E2LogP0_exact : (q11EdgeS000G033082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082E2LogP0 := by
  have hBridge1 : q11EdgeS000G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082E2LogP1_exact : (q11EdgeS000G033082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082E2LogP1 := by
  have hBridge1 : q11EdgeS000G033082E2LogP1 = N3.frac (132446991901357414951849) (3367557438988494190554025) := rfl
  have hBridge2 : q11EdgeS000G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt4 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge8 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge10 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132446991901357414951849 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1 * 3367557438988494190554025 := rfl
  have hBridge15 : (q11EdgeS000G033082E2LogP0 * (q11EdgeS000G033082E2LogY ^ 2)) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132446991901357414951849 : Int) * 3367557438988494190554025 = (132446991901357414951849 : Int) * 3367557438988494190554025 := rfl
  have hBridge19 : (q11EdgeS000G033082E2LogP0 * (q11EdgeS000G033082E2LogY ^ 2)) = q11EdgeS000G033082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 0 q11EdgeS000G033082E2LogP0 q11EdgeS000G033082E2LogP1 q11EdgeS000G033082E2LogP0_exact hBridge19
theorem q11EdgeS000G033082E2LogP2_exact : (q11EdgeS000G033082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082E2LogP2 := by
  have hBridge1 : q11EdgeS000G033082E2LogP2 = N3.frac (17542205663718236664266809361397703222988518801) (11340443104886745772617113223934957087536443700625) := rfl
  have hBridge2 : q11EdgeS000G033082E2LogP1 = N3.frac (132446991901357414951849) (3367557438988494190554025) := rfl
  have hBridge3 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt4 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge8 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge10 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge9.trans hBridge8
  have hInt11 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11340443104886745772617113223934957087536443700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132446991901357414951849 : Int) * (132446991901357414951849 : Int) * (11340443104886745772617113223934957087536443700625 : Int) = (17542205663718236664266809361397703222988518801 : Int) * 3367557438988494190554025 * 3367557438988494190554025 := rfl
  have hBridge15 : (q11EdgeS000G033082E2LogP1 * (q11EdgeS000G033082E2LogY ^ 2)) = N3.frac (17542205663718236664266809361397703222988518801) (11340443104886745772617113223934957087536443700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11340443104886745772617113223934957087536443700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11340443104886745772617113223934957087536443700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17542205663718236664266809361397703222988518801 : Int) * 11340443104886745772617113223934957087536443700625 = (17542205663718236664266809361397703222988518801 : Int) * 11340443104886745772617113223934957087536443700625 := rfl
  have hBridge19 : (q11EdgeS000G033082E2LogP1 * (q11EdgeS000G033082E2LogY ^ 2)) = q11EdgeS000G033082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 1 q11EdgeS000G033082E2LogP1 q11EdgeS000G033082E2LogP2 q11EdgeS000G033082E2LogP1_exact hBridge19
theorem q11EdgeS000G033082E2LogP3_exact : (q11EdgeS000G033082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082E2LogP3 := by
  have hBridge1 : q11EdgeS000G033082E2LogP3 = N3.frac (2323412371474435467610770464235814688861954769188816864258139246213049) (38189593539287137001680814158774281211450238252927624610502290089988765625) := rfl
  have hBridge2 : q11EdgeS000G033082E2LogP2 = N3.frac (17542205663718236664266809361397703222988518801) (11340443104886745772617113223934957087536443700625) := rfl
  have hBridge3 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt4 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge8 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge10 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge9.trans hBridge8
  have hInt11 : (11340443104886745772617113223934957087536443700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38189593539287137001680814158774281211450238252927624610502290089988765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17542205663718236664266809361397703222988518801 : Int) * (132446991901357414951849 : Int) * (38189593539287137001680814158774281211450238252927624610502290089988765625 : Int) = (2323412371474435467610770464235814688861954769188816864258139246213049 : Int) * 11340443104886745772617113223934957087536443700625 * 3367557438988494190554025 := rfl
  have hBridge15 : (q11EdgeS000G033082E2LogP2 * (q11EdgeS000G033082E2LogY ^ 2)) = N3.frac (2323412371474435467610770464235814688861954769188816864258139246213049) (38189593539287137001680814158774281211450238252927624610502290089988765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38189593539287137001680814158774281211450238252927624610502290089988765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38189593539287137001680814158774281211450238252927624610502290089988765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2323412371474435467610770464235814688861954769188816864258139246213049 : Int) * 38189593539287137001680814158774281211450238252927624610502290089988765625 = (2323412371474435467610770464235814688861954769188816864258139246213049 : Int) * 38189593539287137001680814158774281211450238252927624610502290089988765625 := rfl
  have hBridge19 : (q11EdgeS000G033082E2LogP2 * (q11EdgeS000G033082E2LogY ^ 2)) = q11EdgeS000G033082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 2 q11EdgeS000G033082E2LogP2 q11EdgeS000G033082E2LogP3 q11EdgeS000G033082E2LogP2_exact hBridge19
theorem q11EdgeS000G033082E2LogP4_exact : (q11EdgeS000G033082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082E2LogP4 := by
  have hBridge1 : q11EdgeS000G033082E2LogP4 = N3.frac (307728979548188180128066769750801519574384793305380434040607622004838047831307723063930477601) (128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625) := rfl
  have hBridge2 : q11EdgeS000G033082E2LogP3 = N3.frac (2323412371474435467610770464235814688861954769188816864258139246213049) (38189593539287137001680814158774281211450238252927624610502290089988765625) := rfl
  have hBridge3 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt4 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge8 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge10 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge9.trans hBridge8
  have hInt11 : (38189593539287137001680814158774281211450238252927624610502290089988765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2323412371474435467610770464235814688861954769188816864258139246213049 : Int) * (132446991901357414951849 : Int) * (128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625 : Int) = (307728979548188180128066769750801519574384793305380434040607622004838047831307723063930477601 : Int) * 38189593539287137001680814158774281211450238252927624610502290089988765625 * 3367557438988494190554025 := rfl
  have hBridge15 : (q11EdgeS000G033082E2LogP3 * (q11EdgeS000G033082E2LogY ^ 2)) = N3.frac (307728979548188180128066769750801519574384793305380434040607622004838047831307723063930477601) (128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (307728979548188180128066769750801519574384793305380434040607622004838047831307723063930477601 : Int) * 128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625 = (307728979548188180128066769750801519574384793305380434040607622004838047831307723063930477601 : Int) * 128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625 := rfl
  have hBridge19 : (q11EdgeS000G033082E2LogP3 * (q11EdgeS000G033082E2LogY ^ 2)) = q11EdgeS000G033082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 3 q11EdgeS000G033082E2LogP3 q11EdgeS000G033082E2LogP4 q11EdgeS000G033082E2LogP3_exact hBridge19
theorem q11EdgeS000G033082E2LogP5_exact : (q11EdgeS000G033082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082E2LogP5 := by
  have hBridge1 : q11EdgeS000G033082E2LogP5 = N3.frac (40757777662031861471053746180147304574490975380823116138973262782178904797659426194597820880760305447901444988034249) (433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625) := rfl
  have hBridge2 : q11EdgeS000G033082E2LogP4 = N3.frac (307728979548188180128066769750801519574384793305380434040607622004838047831307723063930477601) (128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625) := rfl
  have hBridge3 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt4 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge8 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge10 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge9.trans hBridge8
  have hInt11 : (128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (307728979548188180128066769750801519574384793305380434040607622004838047831307723063930477601 : Int) * (132446991901357414951849 : Int) * (433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625 : Int) = (40757777662031861471053746180147304574490975380823116138973262782178904797659426194597820880760305447901444988034249 : Int) * 128605649815173334780940105450775104764497228158778190668077265574636110977389472002690244625390625 * 3367557438988494190554025 := rfl
  have hBridge15 : (q11EdgeS000G033082E2LogP4 * (q11EdgeS000G033082E2LogY ^ 2)) = N3.frac (40757777662031861471053746180147304574490975380823116138973262782178904797659426194597820880760305447901444988034249) (433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40757777662031861471053746180147304574490975380823116138973262782178904797659426194597820880760305447901444988034249 : Int) * 433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625 = (40757777662031861471053746180147304574490975380823116138973262782178904797659426194597820880760305447901444988034249 : Int) * 433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625 := rfl
  have hBridge19 : (q11EdgeS000G033082E2LogP4 * (q11EdgeS000G033082E2LogY ^ 2)) = q11EdgeS000G033082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 4 q11EdgeS000G033082E2LogP4 q11EdgeS000G033082E2LogP5 q11EdgeS000G033082E2LogP4_exact hBridge19
theorem q11EdgeS000G033082E2LogP6_exact : (q11EdgeS000G033082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082E2LogP6 := by
  have hBridge1 : q11EdgeS000G033082E2LogP6 = N3.frac (5398245047920460110601156831820860248962854884005688483371596064659591394378238961985763831047552011834506133118541446552113132487497876401) (1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625) := rfl
  have hBridge2 : q11EdgeS000G033082E2LogP5 = N3.frac (40757777662031861471053746180147304574490975380823116138973262782178904797659426194597820880760305447901444988034249) (433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625) := rfl
  have hBridge3 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hInt4 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge8 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge10 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge9.trans hBridge8
  have hInt11 : (433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40757777662031861471053746180147304574490975380823116138973262782178904797659426194597820880760305447901444988034249 : Int) * (132446991901357414951849 : Int) * (1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625 : Int) = (5398245047920460110601156831820860248962854884005688483371596064659591394378238961985763831047552011834506133118541446552113132487497876401 : Int) * 433086912731036226515543113155997670693000742995189046699673000649340862241797680390884775124348896282386572071550791015625 * 3367557438988494190554025 := rfl
  have hBridge15 : (q11EdgeS000G033082E2LogP5 * (q11EdgeS000G033082E2LogY ^ 2)) = N3.frac (5398245047920460110601156831820860248962854884005688483371596064659591394378238961985763831047552011834506133118541446552113132487497876401) (1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5398245047920460110601156831820860248962854884005688483371596064659591394378238961985763831047552011834506133118541446552113132487497876401 : Int) * 1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625 = (5398245047920460110601156831820860248962854884005688483371596064659591394378238961985763831047552011834506133118541446552113132487497876401 : Int) * 1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625 := rfl
  have hBridge19 : (q11EdgeS000G033082E2LogP5 * (q11EdgeS000G033082E2LogY ^ 2)) = q11EdgeS000G033082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2LogY ^ 2) 5 q11EdgeS000G033082E2LogP5 q11EdgeS000G033082E2LogP6 q11EdgeS000G033082E2LogP5_exact hBridge19
def q11EdgeS000G033082E2LogPositive : QI := ⟨((-983105159623 : Rat) / 549755813888), ((-1966210315883 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G033082E2LogPositive_exact : logPos q11EdgeS000G033082E2LogArgument q11EdgeS000G033082E2LogK = q11EdgeS000G033082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082E2LogArgument q11EdgeS000G033082E2LogK q11EdgeS000G033082E2LogDown q11EdgeS000G033082E2LogUp q11EdgeS000G033082E2LogY q11EdgeS000G033082E2LogH0 q11EdgeS000G033082E2LogP6 q11EdgeS000G033082E2LogPositive
    q11EdgeS000G033082E2LogDown_exact q11EdgeS000G033082E2LogUp_exact q11EdgeS000G033082E2LogY_exact q11EdgeS000G033082E2LogH0_exact q11EdgeS000G033082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082E2LogDown = N3.frac (735578952819) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082E2LogUp = N3.frac (183894738205) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G033082E2LogY = N3.frac (-363932674957) (1835090580595) := rfl
  have hBridge7 : q11EdgeS000G033082E2LogH0 = N3.frac (304159496313258188664954826987085238327145940770587572804120261073014934295934628061027056827139282791906510624877778137707612) (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125) := rfl
  have hBridge8 : q11EdgeS000G033082E2LogP6 = N3.frac (5398245047920460110601156831820860248962854884005688483371596064659591394378238961985763831047552011834506133118541446552113132487497876401) (1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735578952819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735578952818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1835090580595 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1835090580594 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-363932674957 : Int) * 1 < (0 : Int) * 1835090580595 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363932674956 rfl
  have hBridge16 : q11EdgeS000G033082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G033082E2LogY) = N3.frac (363932674957) (1835090580595) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-363932674957) (1835090580595))
  have hInt18 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-363932674957 : Int) * (304159496313258188664954826987085238327145940770587572804120261073014934295934628061027056827139282791906510624877778137707612 : Int) * (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 : Int) = (-110693579106857832225021586826979063676966082091964221239225472003423524127129088640654451031853648340473015601575711388842705143100672684 : Int) * 1835090580595 * 300129230522608104975271377417106385790249514895666009362873389449993217533565792510883149161173785123693894445584698173828125 := rfl
  have hBridge22 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0) = N3.frac (-110693579106857832225021586826979063676966082091964221239225472003423524127129088640654451031853648340473015601575711388842705143100672684) (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110693579106857832225021586826979063676966082091964221239225472003423524127129088640654451031853648340473015601575711388842705143100672684 : Int) * (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 : Int) = (-221387158213715664450043173653958127353932164183928442478450944006847048254258177281308902063707296680946031203151422777685410286201345368 : Int) * 1 * 550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) = N3.frac (-221387158213715664450043173653958127353932164183928442478450944006847048254258177281308902063707296680946031203151422777685410286201345368) (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2676378782187919135523328755122934681447212275255498623491647180335439443870591952839948869984444107229234234611541468925582020400408895945833330413035888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363932674957 : Int) * (5398245047920460110601156831820860248962854884005688483371596064659591394378238961985763831047552011834506133118541446552113132487497876401 : Int) * (2676378782187919135523328755122934681447212275255498623491647180335439443870591952839948869984444107229234234611541468925582020400408895945833330413035888671875 : Int) = (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757 : Int) * 1835090580595 * 1458445054695961835289477352734106267697379301012791390051730472756641698079225136931829225296336989631276798217193057569044984769540438711181640625 := rfl
  have hBridge32 : ((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) = N3.frac (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757) (2676378782187919135523328755122934681447212275255498623491647180335439443870591952839948869984444107229234234611541468925582020400408895945833330413035888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1835090580595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-363932674957 : Int) * (-363932674957 : Int) * (3367557438988494190554025 : Int) = (132446991901357414951849 : Int) * 1835090580595 * 1835090580595 := rfl
  have hBridge37 : (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) = N3.frac (132446991901357414951849) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G033082E2LogY ^ 2) = (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogY) := pow_two q11EdgeS000G033082E2LogY
  have hBridge39 : (q11EdgeS000G033082E2LogY ^ 2) = N3.frac (132446991901357414951849) (3367557438988494190554025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3367557438988494190554025 - (132446991901357414951849 : Int) * 1) * (3367557438988494190554025 : Int) = (3235110447087136775602176 : Int) * 1 * 3367557438988494190554025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2)) = N3.frac (3235110447087136775602176) (3367557438988494190554025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2676378782187919135523328755122934681447212275255498623491647180335439443870591952839948869984444107229234234611541468925582020400408895945833330413035888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3367557438988494190554025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2571116043448745018169851591901120905287883522139925046650119948591307477226068640038197055573735051008999410084990196480707986069585336430391774412800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3235110447087136775602176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757 : Int) * 3367557438988494190554025 * (2571116043448745018169851591901120905287883522139925046650119948591307477226068640038197055573735051008999410084990196480707986069585336430391774412800000000000 : Int) = (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757 : Int) * 2676378782187919135523328755122934681447212275255498623491647180335439443870591952839948869984444107229234234611541468925582020400408895945833330413035888671875 * (3235110447087136775602176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))) = N3.frac (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757) (2571116043448745018169851591901120905287883522139925046650119948591307477226068640038197055573735051008999410084990196480707986069585336430391774412800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2571116043448745018169851591901120905287883522139925046650119948591307477226068640038197055573735051008999410084990196480707986069585336430391774412800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757 : Int) * (1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000 : Int) = (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757 : Int) * 1 * 2571116043448745018169851591901120905287883522139925046650119948591307477226068640038197055573735051008999410084990196480707986069585336430391774412800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2)))) = N3.frac (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757) (1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G033082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G033082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G033082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G033082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183894738205 : Int) * 1099511627776 - (735578952819 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G033082E2LogUp - q11EdgeS000G033082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735578952819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735578952819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735578952819 : Int) = (1 : Int) * 1099511627776 * (735578952819 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G033082E2LogUp - q11EdgeS000G033082E2LogDown) / q11EdgeS000G033082E2LogDown) = N3.frac (1) (735578952819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (59392780603666009919723571772915892912150109361432268577617770812459202723922185584882351983753279678307886372963273538704354478207421271542049988935680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-221387158213715664450043173653958127353932164183928442478450944006847048254258177281308902063707296680946031203151422777685410286201345368 : Int) * 1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000 - (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757 : Int) * 550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375) * (59392780603666009919723571772915892912150109361432268577617770812459202723922185584882351983753279678307886372963273538704354478207421271542049988935680000000000 : Int) = (-23873730370368562124652351052511047837154485932353704425007043605771397741888933886605381475563673146133963113514032132164786386219777368557632283371190687270799 : Int) * 550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 * 1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) = N3.frac (-23873730370368562124652351052511047837154485932353704425007043605771397741888933886605381475563673146133963113514032132164786386219777368557632283371190687270799) (59392780603666009919723571772915892912150109361432268577617770812459202723922185584882351983753279678307886372963273538704354478207421271542049988935680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G033082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (59392780603666009919723571772915892912150109361432268577617770812459202723922185584882351983753279678307886372963273538704354478207421271542049988935680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23873730370368562124652351052511047837154485932353704425007043605771397741888933886605381475563673146133963113514032132164786386219777368557632283371190687270799 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 59392780603666009919723571772915892912150109361432268577617770812459202723922185584882351983753279678307886372963273538704354478207421271542049988935680000000000) * (2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 : Int) = (-5186015977170974844956030120098520332541953075735241798450353592165231008886457611293822293454062117432394186169857255935785478962862867269922928204382941022501202548851 : Int) * 59392780603666009919723571772915892912150109361432268577617770812459202723922185584882351983753279678307886372963273538704354478207421271542049988935680000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) + ((q11EdgeS000G033082E2LogK : Rat) * L2.hi)) = N3.frac (-5186015977170974844956030120098520332541953075735241798450353592165231008886457611293822293454062117432394186169857255935785478962862867269922928204382941022501202548851) (2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-221387158213715664450043173653958127353932164183928442478450944006847048254258177281308902063707296680946031203151422777685410286201345368 : Int) * 1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000 + (1964597760363071698221295079143241047437920762867602164957873370046059429782690037266438067585995811133518737820853117017982777007063641518472893989757 : Int) * 550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375) * (296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000 : Int) = (-119368650944198645335522630684316912621595065745449129680203017818319491748165212873424110160723978505939750823884503787589791868790843865524759035321476413086261 : Int) * 550764323893263502632723460102043128984711040179804837970922034283263601282483384079427861050380388574333202649204669406058090139990234375 * 1285558021724372509084925795950560452643941761069962523325059974295653738613034320019098527786867525504499705042495098240353993034792668215195887206400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) = N3.frac (-119368650944198645335522630684316912621595065745449129680203017818319491748165212873424110160723978505939750823884503787589791868790843865524759035321476413086261) (296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735578952819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-119368650944198645335522630684316912621595065745449129680203017818319491748165212873424110160723978505939750823884503787589791868790843865524759035321476413086261 : Int) * 735578952819 + (1 : Int) * 296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000) * (296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000 : Int) = (-119368650943794930816666077188676514599527825457573572372199620913573219468918295246944246729507415352087571030427602126510705001077220613654469436447876413086261 : Int) * 296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000 * 735578952819 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) + ((q11EdgeS000G033082E2LogUp - q11EdgeS000G033082E2LogDown) / q11EdgeS000G033082E2LogDown)) = N3.frac (-119368650943794930816666077188676514599527825457573572372199620913573219468918295246944246729507415352087571030427602126510705001077220613654469436447876413086261) (296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G033082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-119368650943794930816666077188676514599527825457573572372199620913573219468918295246944246729507415352087571030427602126510705001077220613654469436447876413086261 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000) * (2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 : Int) = (-5186015968303319768713944125177471653973185107747701674603116304968960579918659252951954591544392466705528287175911051530548117695760338319525120341197870358603209385869 : Int) * 296963903018330049598617858864579464560750546807161342888088854062296013619610927924411759918766398391539431864816367693521772391037106357710249944678400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) + ((q11EdgeS000G033082E2LogUp - q11EdgeS000G033082E2LogDown) / q11EdgeS000G033082E2LogDown)) + ((q11EdgeS000G033082E2LogK : Rat) * L2.lo)) = N3.frac (-5186015968303319768713944125177471653973185107747701674603116304968960579918659252951954591544392466705528287175911051530548117695760338319525120341197870358603209385869) (2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1966210319246 : Int) * 2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 ≤ (-5186015977170974844956030120098520332541953075735241798450353592165231008886457611293822293454062117432394186169857255935785478962862867269922928204382941022501202548851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 907077635605420191889574110665480738503329823570443069713686024902600727576083424673049359896932734607471835690463441641204326714068369057292468239496942595356831514624 rfl
  have hInt115 : (-5186015977170974844956030120098520332541953075735241798450353592165231008886457611293822293454062117432394186169857255935785478962862867269922928204382941022501202548851 : Int) * 1099511627776 < ((-1966210319246 : Int)+1) * 2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1992960479807959198721928417308928095097749735093241919427806690549508780427929543338784233059770374684905428614383899115844231792153372717221691376503057404643168485375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) + ((q11EdgeS000G033082E2LogK : Rat) * L2.hi))) = N3.frac (-1966210319246) 1099511627776 := root129_rdn_cert (-1966210319246 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1966210315883 : Int)-1) * 2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 < (-5186015968303319768713944125177471653973185107747701674603116304968960579918659252951954591544392466705528287175911051530548117695760338319525120341197870358603209385869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1068801050869266269432776238782856608501954053650014781708879225588191285491990187629731224582785471334501218173056842886826154134631009533397188851564402445414517702655 rfl
  have hInt119 : (-5186015968303319768713944125177471653973185107747701674603116304968960579918659252951954591544392466705528287175911051530548117695760338319525120341197870358603209385869 : Int) * 1099511627776 ≤ (-1966210315883 : Int) * 2900038115413379390611502527974408833601079558663684989141492715452109508004012968011833592956703109292377264304847340757048558506221741774514159616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1831237064544113121178726289191552225099125505013670207432613489863918222512022780382102368373917637957876046131790497870222404371590732241116970764435597554585482297344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) + ((q11EdgeS000G033082E2LogUp - q11EdgeS000G033082E2LogDown) / q11EdgeS000G033082E2LogDown)) + ((q11EdgeS000G033082E2LogK : Rat) * L2.lo))) = N3.frac (-1966210315883) 1099511627776 := root129_rup_cert (-1966210315883 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G033082E2LogPositive.lo = N3.frac (-983105159623) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G033082E2LogPositive.hi = N3.frac (-1966210315883) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1966210319246 : Int) * 549755813888 = (-983105159623 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) + ((q11EdgeS000G033082E2LogK : Rat) * L2.hi))) = q11EdgeS000G033082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1966210315883 : Int) * 1099511627776 = (-1966210315883 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G033082E2LogY * q11EdgeS000G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G033082E2LogY) * q11EdgeS000G033082E2LogP6) / ((1 : Rat) - (q11EdgeS000G033082E2LogY ^ 2))))) + ((q11EdgeS000G033082E2LogUp - q11EdgeS000G033082E2LogDown) / q11EdgeS000G033082E2LogDown)) + ((q11EdgeS000G033082E2LogK : Rat) * L2.lo))) = q11EdgeS000G033082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G033082E2LogValue : QI := ⟨((-983105159623 : Rat) / 549755813888), ((-1966210315883 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G033082E2LogValue_exact : logI q11EdgeS000G033082E2LogArgument = q11EdgeS000G033082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082E2LogArgument q11EdgeS000G033082E2LogK q11EdgeS000G033082E2LogPositive q11EdgeS000G033082E2LogValue q11EdgeS000G033082E2LogK_exact q11EdgeS000G033082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082E2LogArgument = N3.frac (261675462183175879407967473858996570122321) (1564564686204725299141100629891458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt7 : (0 : Int) * 1564564686204725299141100629891458025000000 < (261675462183175879407967473858996570122321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261675462183175879407967473858996570122320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082E2LogPositive.lo = N3.frac (-983105159623) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G033082E2LogPositive.hi = N3.frac (-1966210315883) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G033082E2LogValue.lo = N3.frac (-983105159623) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G033082E2LogValue.hi = N3.frac (-1966210315883) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-983105159623 : Int) * 549755813888 = (-983105159623 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G033082E2LogPositive.lo = q11EdgeS000G033082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1966210315883 : Int) * 1099511627776 = (-1966210315883 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G033082E2LogPositive.hi = q11EdgeS000G033082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082E2AtanMagnitude : Rat := ((506224790935384036361 : Rat) / 73565774825000000000)
def q11EdgeS000G033082E2AtanReduced : Rat := ((73565774825000000000 : Rat) / 506224790935384036361)
def q11EdgeS000G033082E2AtanRatio : Rat := ((-211961691635384036361 : Rat) / 2098464938566536145444)
def q11EdgeS000G033082E2AtanDown : Rat := ((-6941215109 : Rat) / 68719476736)
def q11EdgeS000G033082E2AtanUp : Rat := ((-111059441743 : Rat) / 1099511627776)
def q11EdgeS000G033082E2AtanIndex : Nat := 1
theorem q11EdgeS000G033082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082E2AtanArgument = q11EdgeS000G033082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082E2AtanArgument = N3.frac (506224790935384036361) (73565774825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (0 : Int) * 73565774825000000000 ≤ (506224790935384036361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506224790935384036361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082E2AtanMagnitude = N3.frac (506224790935384036361) (73565774825000000000) := rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (506224790935384036361 : Int) * 73565774825000000000 = (506224790935384036361 : Int) * 73565774825000000000 := rfl
  have hBridge11 : q11EdgeS000G033082E2AtanArgument = q11EdgeS000G033082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082E2AtanMagnitude = q11EdgeS000G033082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G033082E2AtanMagnitude = N3.frac (506224790935384036361) (73565774825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt5 : (1 : Int) * 73565774825000000000 < (506224790935384036361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432659016110384036360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73565774825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73565774825000000000 * (506224790935384036361 : Int) = (73565774825000000000 : Int) * 1 * (506224790935384036361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082E2AtanMagnitude) = N3.frac (73565774825000000000) (506224790935384036361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082E2AtanReduced = N3.frac (73565774825000000000) (506224790935384036361) := rfl
  have hInt14 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73565774825000000000 : Int) * 506224790935384036361 = (73565774825000000000 : Int) * 506224790935384036361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082E2AtanMagnitude) = q11EdgeS000G033082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082E2AtanIndex_exact : atIdx q11EdgeS000G033082E2AtanReduced = q11EdgeS000G033082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G033082E2AtanReduced = N3.frac (73565774825000000000) (506224790935384036361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (506224790935384036361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506224790935384036360 rfl
  have hInt12 : (1 : Int) * 506224790935384036361 ≤ (73565774825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82301407664615963639 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G033082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (506224790935384036361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506224790935384036360 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (73565774825000000000 : Int) * 8 < (3 : Int) * 506224790935384036361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930148174206152109082 rfl
  have hBridge25 : q11EdgeS000G033082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G033082E2AtanIndex]
theorem q11EdgeS000G033082E2AtanRatio_exact : (q11EdgeS000G033082E2AtanReduced - (q11EdgeS000G033082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082E2AtanReduced * ((q11EdgeS000G033082E2AtanIndex : Rat) / 4)) = q11EdgeS000G033082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G033082E2AtanReduced = N3.frac (73565774825000000000) (506224790935384036361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G033082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G033082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G033082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2024899163741536145444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73565774825000000000 : Int) * 4 - (1 : Int) * 506224790935384036361) * (2024899163741536145444 : Int) = (-211961691635384036361 : Int) * 506224790935384036361 * 4 := rfl
  have hBridge16 : (q11EdgeS000G033082E2AtanReduced - ((q11EdgeS000G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-211961691635384036361) (2024899163741536145444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73565774825000000000 : Int) * (1 : Int) * (506224790935384036361 : Int) = (18391443706250000000 : Int) * 506224790935384036361 * 4 := rfl
  have hBridge22 : (q11EdgeS000G033082E2AtanReduced * ((q11EdgeS000G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (18391443706250000000) (506224790935384036361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 506224790935384036361 + (18391443706250000000 : Int) * 1) * (506224790935384036361 : Int) = (524616234641634036361 : Int) * 1 * 506224790935384036361 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082E2AtanReduced * ((q11EdgeS000G033082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (524616234641634036361) (506224790935384036361) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2024899163741536145444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (506224790935384036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2098464938566536145444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (524616234641634036361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-211961691635384036361 : Int) * 506224790935384036361 * (2098464938566536145444 : Int) = (-211961691635384036361 : Int) * 2024899163741536145444 * (524616234641634036361 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082E2AtanReduced - ((q11EdgeS000G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082E2AtanReduced * ((q11EdgeS000G033082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-211961691635384036361) (2098464938566536145444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082E2AtanRatio = N3.frac (-211961691635384036361) (2098464938566536145444) := rfl
  have hInt35 : (2098464938566536145444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2098464938566536145444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-211961691635384036361 : Int) * 2098464938566536145444 = (-211961691635384036361 : Int) * 2098464938566536145444 := rfl
  have hBridge38 : ((q11EdgeS000G033082E2AtanReduced - ((q11EdgeS000G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082E2AtanReduced * ((q11EdgeS000G033082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082E2AtanDown_exact : rdn q11EdgeS000G033082E2AtanRatio = q11EdgeS000G033082E2AtanDown := by
  have hBridge1 : q11EdgeS000G033082E2AtanRatio = N3.frac (-211961691635384036361) (2098464938566536145444) := rfl
  have hInt2 : 0 < (2098464938566536145444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111059441744 : Int) * 2098464938566536145444 ≤ (-211961691635384036361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381094614639947451200 rfl
  have hInt4 : (-211961691635384036361 : Int) * 1099511627776 < ((-111059441744 : Int)+1) * 2098464938566536145444 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1717370323926588694243 rfl
  have hBridge5 : (rdn q11EdgeS000G033082E2AtanRatio) = N3.frac (-111059441744) 1099511627776 := root129_rdn_cert (-111059441744 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111059441744 : Int) * 68719476736 = (-6941215109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082E2AtanRatio) = q11EdgeS000G033082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082E2AtanUp_exact : rup q11EdgeS000G033082E2AtanRatio = q11EdgeS000G033082E2AtanUp := by
  have hBridge1 : q11EdgeS000G033082E2AtanRatio = N3.frac (-211961691635384036361) (2098464938566536145444) := rfl
  have hInt2 : 0 < (2098464938566536145444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111059441743 : Int)-1) * 2098464938566536145444 < (-211961691635384036361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381094614639947451199 rfl
  have hInt4 : (-211961691635384036361 : Int) * 1099511627776 ≤ (-111059441743 : Int) * 2098464938566536145444 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1717370323926588694244 rfl
  have hBridge5 : (rup q11EdgeS000G033082E2AtanRatio) = N3.frac (-111059441743) 1099511627776 := root129_rup_cert (-111059441743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082E2AtanUp = N3.frac (-111059441743) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111059441743 : Int) * 1099511627776 = (-111059441743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082E2AtanRatio) = q11EdgeS000G033082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082E2AtanH0 : Rat := ((8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS000G033082E2AtanH1 : Rat := ((570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS000G033082E2AtanH2 : Rat := ((72453745521546761606812862129724114223274975666257171712807217358573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G033082E2AtanH3 : Rat := ((2190400531771314067461862206312655474549197775 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G033082E2AtanH4 : Rat := ((51512407106861408413727 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G033082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082E2AtanP1 : Rat := ((48180467189409881881 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G033082E2AtanP2 : Rat := ((2321357418589802162758940208174372098161 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G033082E2AtanP3 : Rat := ((111844084941259184098013248894247667028216190951017147320841 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G033082E2AtanP4 : Rat := ((5388700264841909975693684987323209210912462729155427305089817143593069419581921 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G033082E2AtanP5 : Rat := ((259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G033082E2AtanP6 : Rat := ((12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G033082E2AtanH6_exact : hsum (-q11EdgeS000G033082E2AtanDown ^ 2) 6 0 = q11EdgeS000G033082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge8 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (-48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082E2AtanH5_exact : hsum (-q11EdgeS000G033082E2AtanDown ^ 2) 5 1 = q11EdgeS000G033082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge8 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (-48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48180467189409881881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH6)) = q11EdgeS000G033082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082E2AtanDown ^ 2) 5 0 q11EdgeS000G033082E2AtanH6 q11EdgeS000G033082E2AtanH5 q11EdgeS000G033082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_57a0b9300637891f : q11EdgeS000G033082E2AtanH4 = N3.frac (51512407106861408413727) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanH4_exact : hsum (-q11EdgeS000G033082E2AtanDown ^ 2) 4 2 = q11EdgeS000G033082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge8 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (-48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082E2AtanH4 = N3.frac (51512407106861408413727) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_57a0b9300637891f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48180467189409881881 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-48180467189409881881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH5) = N3.frac (-48180467189409881881) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-48180467189409881881 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51512407106861408413727 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH5)) = N3.frac (51512407106861408413727) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51512407106861408413727 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51512407106861408413727 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH5)) = q11EdgeS000G033082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082E2AtanDown ^ 2) 4 1 q11EdgeS000G033082E2AtanH5 q11EdgeS000G033082E2AtanH4 q11EdgeS000G033082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c3be938b47687e4 : q11EdgeS000G033082E2AtanH3 = N3.frac (2190400531771314067461862206312655474549197775) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanH3_exact : hsum (-q11EdgeS000G033082E2AtanDown ^ 2) 3 3 = q11EdgeS000G033082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge8 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (-48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082E2AtanH3 = N3.frac (2190400531771314067461862206312655474549197775) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6c3be938b47687e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082E2AtanH4 = N3.frac (51512407106861408413727) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_57a0b9300637891f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48180467189409881881 : Int) * (51512407106861408413727 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2481891840459660507167700382790330648980487 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH4) = N3.frac (-2481891840459660507167700382790330648980487) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2481891840459660507167700382790330648980487 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2190400531771314067461862206312655474549197775 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH4)) = N3.frac (2190400531771314067461862206312655474549197775) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2190400531771314067461862206312655474549197775 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2190400531771314067461862206312655474549197775 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH4)) = q11EdgeS000G033082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082E2AtanDown ^ 2) 3 2 q11EdgeS000G033082E2AtanH4 q11EdgeS000G033082E2AtanH3 q11EdgeS000G033082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_681c9cbddfc03815 : q11EdgeS000G033082E2AtanH2 = N3.frac (72453745521546761606812862129724114223274975666257171712807217358573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanH2_exact : hsum (-q11EdgeS000G033082E2AtanDown ^ 2) 2 4 = q11EdgeS000G033082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge8 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (-48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082E2AtanH2 = N3.frac (72453745521546761606812862129724114223274975666257171712807217358573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_681c9cbddfc03815
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082E2AtanH3 = N3.frac (2190400531771314067461862206312655474549197775) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6c3be938b47687e4
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-48180467189409881881 : Int) * (2190400531771314067461862206312655474549197775 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-105534520952673754968866211011899074743865089264672477286058014775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH3) = N3.frac (-105534520952673754968866211011899074743865089264672477286058014775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-105534520952673754968866211011899074743865089264672477286058014775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72453745521546761606812862129724114223274975666257171712807217358573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH3)) = N3.frac (72453745521546761606812862129724114223274975666257171712807217358573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72453745521546761606812862129724114223274975666257171712807217358573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72453745521546761606812862129724114223274975666257171712807217358573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH3)) = q11EdgeS000G033082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082E2AtanDown ^ 2) 2 3 q11EdgeS000G033082E2AtanH3 q11EdgeS000G033082E2AtanH2 q11EdgeS000G033082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_31ba5729d6b24828 : q11EdgeS000G033082E2AtanH1 = N3.frac (570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanH1_exact : hsum (-q11EdgeS000G033082E2AtanDown ^ 2) 1 5 = q11EdgeS000G033082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge8 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (-48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082E2AtanH1 = N3.frac (570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_31ba5729d6b24828
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082E2AtanH2 = N3.frac (72453745521546761606812862129724114223274975666257171712807217358573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_681c9cbddfc03815
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-48180467189409881881 : Int) * (72453745521546761606812862129724114223274975666257171712807217358573 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3490855308850736917626118935381212385301313171161771877151161784798503088402604752715813 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH2) = N3.frac (-3490855308850736917626118935381212385301313171161771877151161784798503088402604752715813) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3490855308850736917626118935381212385301313171161771877151161784798503088402604752715813 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH2)) = N3.frac (570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH2)) = q11EdgeS000G033082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082E2AtanDown ^ 2) 1 4 q11EdgeS000G033082E2AtanH2 q11EdgeS000G033082E2AtanH1 q11EdgeS000G033082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ced6e8ccef49b86b : q11EdgeS000G033082E2AtanH0 = N3.frac (8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanH0_exact : hsum (-q11EdgeS000G033082E2AtanDown ^ 2) 0 6 = q11EdgeS000G033082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge8 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (-48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082E2AtanH0 = N3.frac (8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_ced6e8ccef49b86b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082E2AtanH1 = N3.frac (570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_31ba5729d6b24828
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-48180467189409881881 : Int) * (570917482744452834771840377674196857930725540999774841766584731526800715961073443987963867 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-27507071045229592209205774987909073985291066576396861572562332786635160882208292748651593910911994634165993827 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH1) = N3.frac (-27507071045229592209205774987909073985291066576396861572562332786635160882208292748651593910911994634165993827) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-27507071045229592209205774987909073985291066576396861572562332786635160882208292748651593910911994634165993827 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH1)) = N3.frac (8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082E2AtanDown ^ 2)) * q11EdgeS000G033082E2AtanH1)) = q11EdgeS000G033082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082E2AtanDown ^ 2) 0 5 q11EdgeS000G033082E2AtanH1 q11EdgeS000G033082E2AtanH0 q11EdgeS000G033082E2AtanH1_exact hBridge33
theorem q11EdgeS000G033082E2AtanP0_exact : (q11EdgeS000G033082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6267492c26d60e88 : q11EdgeS000G033082E2AtanP1 = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanP1_exact : (q11EdgeS000G033082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G033082E2AtanP1 = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6267492c26d60e88
  have hBridge2 : q11EdgeS000G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge10 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48180467189409881881 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082E2AtanP0 * (q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48180467189409881881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (48180467189409881881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082E2AtanP0 * (q11EdgeS000G033082E2AtanDown ^ 2)) = q11EdgeS000G033082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2AtanDown ^ 2) 0 q11EdgeS000G033082E2AtanP0 q11EdgeS000G033082E2AtanP1 q11EdgeS000G033082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24359eb2b2f350aa : q11EdgeS000G033082E2AtanP2 = N3.frac (2321357418589802162758940208174372098161) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanP2_exact : (q11EdgeS000G033082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G033082E2AtanP2 = N3.frac (2321357418589802162758940208174372098161) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_24359eb2b2f350aa
  have hBridge2 : q11EdgeS000G033082E2AtanP1 = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6267492c26d60e88
  have hBridge3 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge10 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48180467189409881881 : Int) * (48180467189409881881 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2321357418589802162758940208174372098161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082E2AtanP1 * (q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (2321357418589802162758940208174372098161) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2321357418589802162758940208174372098161 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2321357418589802162758940208174372098161 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082E2AtanP1 * (q11EdgeS000G033082E2AtanDown ^ 2)) = q11EdgeS000G033082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2AtanDown ^ 2) 1 q11EdgeS000G033082E2AtanP1 q11EdgeS000G033082E2AtanP2 q11EdgeS000G033082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa0eab86eacdbbe4 : q11EdgeS000G033082E2AtanP3 = N3.frac (111844084941259184098013248894247667028216190951017147320841) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanP3_exact : (q11EdgeS000G033082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G033082E2AtanP3 = N3.frac (111844084941259184098013248894247667028216190951017147320841) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fa0eab86eacdbbe4
  have hBridge2 : q11EdgeS000G033082E2AtanP2 = N3.frac (2321357418589802162758940208174372098161) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_24359eb2b2f350aa
  have hBridge3 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge10 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2321357418589802162758940208174372098161 : Int) * (48180467189409881881 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (111844084941259184098013248894247667028216190951017147320841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082E2AtanP2 * (q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (111844084941259184098013248894247667028216190951017147320841) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111844084941259184098013248894247667028216190951017147320841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (111844084941259184098013248894247667028216190951017147320841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082E2AtanP2 * (q11EdgeS000G033082E2AtanDown ^ 2)) = q11EdgeS000G033082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2AtanDown ^ 2) 2 q11EdgeS000G033082E2AtanP2 q11EdgeS000G033082E2AtanP3 q11EdgeS000G033082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ffd30ad1bbdec13 : q11EdgeS000G033082E2AtanP4 = N3.frac (5388700264841909975693684987323209210912462729155427305089817143593069419581921) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanP4_exact : (q11EdgeS000G033082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G033082E2AtanP4 = N3.frac (5388700264841909975693684987323209210912462729155427305089817143593069419581921) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6ffd30ad1bbdec13
  have hBridge2 : q11EdgeS000G033082E2AtanP3 = N3.frac (111844084941259184098013248894247667028216190951017147320841) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fa0eab86eacdbbe4
  have hBridge3 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge10 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111844084941259184098013248894247667028216190951017147320841 : Int) * (48180467189409881881 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (5388700264841909975693684987323209210912462729155427305089817143593069419581921 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082E2AtanP3 * (q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (5388700264841909975693684987323209210912462729155427305089817143593069419581921) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5388700264841909975693684987323209210912462729155427305089817143593069419581921 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (5388700264841909975693684987323209210912462729155427305089817143593069419581921 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082E2AtanP3 * (q11EdgeS000G033082E2AtanDown ^ 2)) = q11EdgeS000G033082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2AtanDown ^ 2) 3 q11EdgeS000G033082E2AtanP3 q11EdgeS000G033082E2AtanP4 q11EdgeS000G033082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23e386acccb5bf82 : q11EdgeS000G033082E2AtanP5 = N3.frac (259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanP5_exact : (q11EdgeS000G033082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G033082E2AtanP5 = N3.frac (259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_23e386acccb5bf82
  have hBridge2 : q11EdgeS000G033082E2AtanP4 = N3.frac (5388700264841909975693684987323209210912462729155427305089817143593069419581921) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6ffd30ad1bbdec13
  have hBridge3 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge10 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5388700264841909975693684987323209210912462729155427305089817143593069419581921 : Int) * (48180467189409881881 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082E2AtanP4 * (q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082E2AtanP4 * (q11EdgeS000G033082E2AtanDown ^ 2)) = q11EdgeS000G033082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2AtanDown ^ 2) 4 q11EdgeS000G033082E2AtanP4 q11EdgeS000G033082E2AtanP5 q11EdgeS000G033082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed89616e23c50d2e : q11EdgeS000G033082E2AtanP6 = N3.frac (12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanP6_exact : (q11EdgeS000G033082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G033082E2AtanP6 = N3.frac (12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_ed89616e23c50d2e
  have hBridge2 : q11EdgeS000G033082E2AtanP5 = N3.frac (259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_23e386acccb5bf82
  have hBridge3 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6941215109 : Int) * (-6941215109 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (48180467189409881881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082E2AtanDown ^ 2) = (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanDown) := pow_two q11EdgeS000G033082E2AtanDown
  have hBridge10 : (q11EdgeS000G033082E2AtanDown ^ 2) = N3.frac (48180467189409881881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259630096303779984456699977274697754206975989419583784903923247670064557862727993230351885013073401 : Int) * (48180467189409881881 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082E2AtanP5 * (q11EdgeS000G033082E2AtanDown ^ 2)) = N3.frac (12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082E2AtanP5 * (q11EdgeS000G033082E2AtanDown ^ 2)) = q11EdgeS000G033082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082E2AtanDown ^ 2) 5 q11EdgeS000G033082E2AtanP5 q11EdgeS000G033082E2AtanP6 q11EdgeS000G033082E2AtanP5_exact hBridge19
def q11EdgeS000G033082E2AtanSeries : QI := ⟨((-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501 : Rat) / (45045 * 2 ^ 468)), ((-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G033082E2AtanShifted : QI := ⟨((472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619 : Rat) / (4295825958251953125 * 2 ^ 468)), ((472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS000G033082E2AtanPositive : QI := ⟨((4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS000G033082E2AtanValue : QI := ⟨((1568435975895 : Rat) / 1099511627776), ((1568435975897 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a3edd999f30b6e9b : q11EdgeS000G033082E2AtanSeries.lo = N3.frac (-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea62d24e57ccf1dc : q11EdgeS000G033082E2AtanSeries.hi = N3.frac (-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanSeries_exact : atser q11EdgeS000G033082E2AtanRatio = q11EdgeS000G033082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082E2AtanRatio q11EdgeS000G033082E2AtanDown q11EdgeS000G033082E2AtanUp q11EdgeS000G033082E2AtanH0 q11EdgeS000G033082E2AtanP6 q11EdgeS000G033082E2AtanSeries
    q11EdgeS000G033082E2AtanDown_exact q11EdgeS000G033082E2AtanUp_exact q11EdgeS000G033082E2AtanH0_exact q11EdgeS000G033082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082E2AtanDown = N3.frac (-6941215109) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G033082E2AtanUp = N3.frac (-111059441743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082E2AtanH0 = N3.frac (8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_ced6e8ccef49b86b
  have hBridge7 : q11EdgeS000G033082E2AtanP6 = N3.frac (12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_ed89616e23c50d2e
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6941215109 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6941215108 rfl
  have hBridge11 : q11EdgeS000G033082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-6941215109 : Int) * (8110192978266102542427844492887143725871448965390931490428200883572469111139909963853065435492311561371488698013 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-56294594037646379590043467736330685061873455750293951752944116852740372490680143253996541656804897863127158112470573878417 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanH0) = N3.frac (-56294594037646379590043467736330685061873455750293951752944116852740372490680143253996541656804897863127158112470573878417) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G033082E2AtanDown) = N3.frac (6941215109) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6941215109) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6941215109 : Int) * (12509099336347599390028167733739883736199203742341898684465042651735385592651592972234991404453295729850194024192947281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (86828349313437829761942701809021570065609283250112930192355977636555083545654156511795739835076346204881349067309597198117668629 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G033082E2AtanDown) * q11EdgeS000G033082E2AtanP6) = N3.frac (86828349313437829761942701809021570065609283250112930192355977636555083545654156511795739835076346204881349067309597198117668629) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (86828349313437829761942701809021570065609283250112930192355977636555083545654156511795739835076346204881349067309597198117668629 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (86828349313437829761942701809021570065609283250112930192355977636555083545654156511795739835076346204881349067309597198117668629 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G033082E2AtanDown) * q11EdgeS000G033082E2AtanP6) / (13 : Rat)) = N3.frac (86828349313437829761942701809021570065609283250112930192355977636555083545654156511795739835076346204881349067309597198117668629) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-56294594037646379590043467736330685061873455750293951752944116852740372490680143253996541656804897863127158112470573878417 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (86828349313437829761942701809021570065609283250112930192355977636555083545654156511795739835076346204881349067309597198117668629 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanH0) - (((-q11EdgeS000G033082E2AtanDown) * q11EdgeS000G033082E2AtanP6) / (13 : Rat))) = N3.frac (-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-56294594037646379590043467736330685061873455750293951752944116852740372490680143253996541656804897863127158112470573878417 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (86828349313437829761942701809021570065609283250112930192355977636555083545654156511795739835076346204881349067309597198117668629 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3455968152651449374053722378631161695849365026465016029409075095806095734081981443720960407910419485808219754557453327239145643391730719611790531 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanH0) + (((-q11EdgeS000G033082E2AtanDown) * q11EdgeS000G033082E2AtanP6) / (13 : Rat))) = N3.frac (-3455968152651449374053722378631161695849365026465016029409075095806095734081981443720960407910419485808219754557453327239145643391730719611790531) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-111059441743 : Int) * 68719476736 - (-6941215109 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS000G033082E2AtanUp - q11EdgeS000G033082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3455968152651449374053722378631161695849365026465016029409075095806095734081981443720960407910419485808219754557453327239145643391730719611790531 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanH0) + (((-q11EdgeS000G033082E2AtanDown) * q11EdgeS000G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G033082E2AtanUp - q11EdgeS000G033082E2AtanDown)) = N3.frac (-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G033082E2AtanSeries.lo = N3.frac (-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3edd999f30b6e9b
  have hBridge53 : q11EdgeS000G033082E2AtanSeries.hi = N3.frac (-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea62d24e57ccf1dc
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanH0) - (((-q11EdgeS000G033082E2AtanDown) * q11EdgeS000G033082E2AtanP6) / (13 : Rat))) = q11EdgeS000G033082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G033082E2AtanDown * q11EdgeS000G033082E2AtanH0) + (((-q11EdgeS000G033082E2AtanDown) * q11EdgeS000G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G033082E2AtanUp - q11EdgeS000G033082E2AtanDown)) = q11EdgeS000G033082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_90a3b4b453f18f95 : q11EdgeS000G033082E2AtanShifted.lo = N3.frac (472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6777de4c40ad16b9 : q11EdgeS000G033082E2AtanShifted.hi = N3.frac (472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanShifted_exact : atanS q11EdgeS000G033082E2AtanReduced = q11EdgeS000G033082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082E2AtanReduced q11EdgeS000G033082E2AtanRatio q11EdgeS000G033082E2AtanIndex q11EdgeS000G033082E2AtanSeries q11EdgeS000G033082E2AtanShifted
    q11EdgeS000G033082E2AtanIndex_exact q11EdgeS000G033082E2AtanRatio_exact q11EdgeS000G033082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G033082E2AtanSeries.lo = N3.frac (-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3edd999f30b6e9b
  have hBridge9 : q11EdgeS000G033082E2AtanSeries.hi = N3.frac (-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea62d24e57ccf1dc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3455968152652051094514464502791411958772901545945570701741998378412328761007002770449931791215046230285276833636653154988182098900313675055389501 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G033082E2AtanSeries.lo) = N3.frac (472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3455968152620225647460804352293734279118183725109692452393999181398957170904785039518434306362960574027479512733604080464706537418471684376995011 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G033082E2AtanSeries.hi) = N3.frac (472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G033082E2AtanShifted.lo = N3.frac (472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_90a3b4b453f18f95
  have hBridge21 : q11EdgeS000G033082E2AtanShifted.hi = N3.frac (472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6777de4c40ad16b9
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G033082E2AtanSeries.lo) = q11EdgeS000G033082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G033082E2AtanSeries.hi) = q11EdgeS000G033082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G033082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c5cd701ba26acd7 : q11EdgeS000G033082E2AtanPositive.lo = N3.frac (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd45eb138a23a462 : q11EdgeS000G033082E2AtanPositive.hi = N3.frac (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082E2AtanPositive_exact : atanP q11EdgeS000G033082E2AtanMagnitude = q11EdgeS000G033082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082E2AtanMagnitude q11EdgeS000G033082E2AtanReduced q11EdgeS000G033082E2AtanShifted q11EdgeS000G033082E2AtanPositive
    q11EdgeS000G033082E2AtanReduced_exact q11EdgeS000G033082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082E2AtanMagnitude = N3.frac (506224790935384036361) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (1 : Int) * 73565774825000000000 < (506224790935384036361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432659016110384036360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082E2AtanShifted.lo = N3.frac (472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_90a3b4b453f18f95
  have hBridge24 : q11EdgeS000G033082E2AtanShifted.hi = N3.frac (472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6777de4c40ad16b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (472484368798733320462259158035190535408848327888106774089109706060903633724237263742834219459716284981501177415122514675502004684968927069166864198230403609773 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082E2AtanShifted.hi) = N3.frac (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (472484368795698209309388803249223487244603300571004155997037139144681478536036611227596454121807282827632944485884419705617868271410719698934195977956554017619 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082E2AtanShifted.lo) = N3.frac (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082E2AtanPositive.lo = N3.frac (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6c5cd701ba26acd7
  have hBridge46 : q11EdgeS000G033082E2AtanPositive.hi = N3.frac (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fd45eb138a23a462
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082E2AtanShifted.hi) = q11EdgeS000G033082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082E2AtanShifted.lo) = q11EdgeS000G033082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082E2AtanValue_exact : atanI q11EdgeS000G033082E2AtanArgument = q11EdgeS000G033082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082E2AtanArgument q11EdgeS000G033082E2AtanMagnitude q11EdgeS000G033082E2AtanPositive q11EdgeS000G033082E2AtanValue
    q11EdgeS000G033082E2AtanMagnitude_exact q11EdgeS000G033082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082E2AtanArgument = N3.frac (506224790935384036361) (73565774825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73565774825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73565774824999999999 rfl
  have hInt7 : (0 : Int) * 73565774825000000000 ≤ (506224790935384036361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506224790935384036361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082E2AtanPositive.lo = N3.frac (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6c5cd701ba26acd7
  have hBridge10 : q11EdgeS000G033082E2AtanPositive.hi = N3.frac (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fd45eb138a23a462
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1568435975895 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 624543426445583502848401998807961302394925247628350371398836908656451056029641076065811124590242409745765112947533611824445212750160768918690885855520449626112 rfl
  have hInt13 : (4670373543724823393300351907134259108416786618744573572009551339317242195737676433004233383650262787943944293005524904345447529935406503703643517415874785807187 : Int) * 1099511627776 < ((1568435975895 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2649501607143977735631027093823555122601052261587673831139135693552738617277159869557016463349905571322689665627892386677161400285933949033309114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS000G033082E2AtanPositive.lo) = N3.frac (1568435975895) 1099511627776 := root129_rdn_cert (1568435975895 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1568435975897 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 687638415028850951252169483554045508592280039891338887482954840638337289786847497613472996878501348519972225813175865896819351508805493944349399298154352869375 rfl
  have hInt17 : (4670373543727858504469592487088173962773428791524833772226603793779544471938566948530517097354705794825926663874463739220673940241841841066384218701329108989101 : Int) * 1099511627776 ≤ (1568435975897 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2586406618560710287227259609077470916403697469324685315055017761570852383519953448009354591061646632548482552762250132604787261527289224007650600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS000G033082E2AtanPositive.hi) = N3.frac (1568435975897) 1099511627776 := root129_rup_cert (1568435975897 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082E2AtanValue.lo = N3.frac (1568435975895) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G033082E2AtanValue.hi = N3.frac (1568435975897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568435975895 : Int) * 1099511627776 = (1568435975895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082E2AtanPositive.lo) = q11EdgeS000G033082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568435975897 : Int) * 1099511627776 = (1568435975897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082E2AtanPositive.hi) = q11EdgeS000G033082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082E2 : EV := ⟨⟨((-750615464373 : Rat) / 1099511627776), ((-750615463691 : Rat) / 1099511627776)⟩, ⟨((-983105159623 : Rat) / 1099511627776), ((-1966210315883 : Rat) / 2199023255552)⟩, ⟨((1568435975895 : Rat) / 1099511627776), ((1568435975897 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G033082E2AtU_exact : edge q11EdgeS000G033082E2U q11EdgeS000G033082Y = q11EdgeS000G033082E2 := by
  refine q11Edge082_exact q11EdgeS000G033082E2U q11EdgeS000G033082Y q11EdgeS000G033082E2LogArgument q11EdgeS000G033082E2AtanArgument q11EdgeS000G033082E2LogValue q11EdgeS000G033082E2AtanValue q11EdgeS000G033082E2
    q11EdgeS000G033082E2LogArgument_exact q11EdgeS000G033082E2AtanArgument_exact q11EdgeS000G033082E2LogValue_exact q11EdgeS000G033082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082E2U = N3.frac (506224790935384036361) (1250825601834534445000) := rfl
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
  have hInt18 : (0 : Int) * 1250825601834534445000 ≤ (506224790935384036361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506224790935384036361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082E2LogValue.lo = N3.frac (-983105159623) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G033082E2LogValue.hi = N3.frac (-1966210315883) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-983105159623 : Int) * (1099511627776 : Int) = (-983105159623 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.lo) = N3.frac (-983105159623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1966210315883 : Int) * (2199023255552 : Int) = (-1966210315883 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.hi) = N3.frac (-1966210315883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082E2AtanValue.lo = N3.frac (1568435975895) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G033082E2AtanValue.hi = N3.frac (1568435975897) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-983105159623 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2082616787399 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2082616787399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (506224790935384036361 : Int) * (-2082616787399 : Int) * (1375297293536983819433090744320000 : Int) = (-1054272247799579918000455222615039 : Int) * 1250825601834534445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1054272247799579918000455222615039) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (1568435975895 : Int) * (4297804042303074435728408576 : Int) = (360572524469127180760546875 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082E2AtanValue.lo) = N3.frac (360572524469127180760546875) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375297293536983819433090744320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1054272247799579918000455222615039 : Int) * 4297804042303074435728408576 + (360572524469127180760546875 : Int) * 1375297293536983819433090744320000) * (1375297293536983819433090744320000 : Int) = (-938889039969459220157080222615039 : Int) * 1375297293536983819433090744320000 * 4297804042303074435728408576 := rfl
  have hBridge57 : ((q11EdgeS000G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082E2AtanValue.lo)) = N3.frac (-938889039969459220157080222615039) (1375297293536983819433090744320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1966210315883 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4165233571435 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4165233571435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (506224790935384036361 : Int) * (-4165233571435 : Int) * (550118917414793527773236297728000 : Int) = (-421708898779345172817042786189607 : Int) * 1250825601834534445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.hi) - (1 : Rat))) = N3.frac (-421708898779345172817042786189607) (550118917414793527773236297728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (1568435975897 : Int) * (4297804042303074435728408576 : Int) = (360572524469586966853203125 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082E2AtanValue.hi) = N3.frac (360572524469586966853203125) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550118917414793527773236297728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-421708898779345172817042786189607 : Int) * 4297804042303074435728408576 + (360572524469586966853203125 : Int) * 550118917414793527773236297728000) * (550118917414793527773236297728000 : Int) = (-375555615647238041059832786189607 : Int) * 550118917414793527773236297728000 * 4297804042303074435728408576 := rfl
  have hBridge77 : ((q11EdgeS000G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082E2AtanValue.hi)) = N3.frac (-375555615647238041059832786189607) (550118917414793527773236297728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375297293536983819433090744320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-750615464373 : Int) * 1375297293536983819433090744320000 ≤ (-938889039969459220157080222615039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1327168792193764671527033803636736 rfl
  have hInt80 : (-938889039969459220157080222615039 : Int) * 1099511627776 < ((-750615464373 : Int)+1) * 1375297293536983819433090744320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48128501343219147906056940683263 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082E2AtanValue.lo))) = N3.frac (-750615464373) 1099511627776 := root129_rdn_cert (-750615464373 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550118917414793527773236297728000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-750615463691 : Int)-1) * 550118917414793527773236297728000 < (-375555615647238041059832786189607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333783425701972892879920948051967 rfl
  have hInt84 : (-375555615647238041059832786189607 : Int) * 1099511627776 ≤ (-750615463691 : Int) * 550118917414793527773236297728000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216335491712820634893315349676032 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082E2AtanValue.hi))) = N3.frac (-750615463691) 1099511627776 := root129_rup_cert (-750615463691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082E2.g.lo = N3.frac (-750615464373) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-750615464373 : Int) * 1099511627776 = (-750615464373 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082E2AtanValue.lo))) = q11EdgeS000G033082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082E2.g.hi = N3.frac (-750615463691) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-750615463691 : Int) * 1099511627776 = (-750615463691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082E2AtanValue.hi))) = q11EdgeS000G033082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082E2.l.lo = N3.frac (-983105159623) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-983105159623 : Int) * 1099511627776 = (-983105159623 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.lo) = q11EdgeS000G033082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082E2.l.hi = N3.frac (-1966210315883) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1966210315883 : Int) * 2199023255552 = (-1966210315883 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082E2LogValue.hi) = q11EdgeS000G033082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082E2.a.lo = N3.frac (1568435975895) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1568435975895 : Int) * 1099511627776 = (1568435975895 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G033082E2AtanValue.lo = q11EdgeS000G033082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082E2.a.hi = N3.frac (1568435975897) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1568435975897 : Int) * 1099511627776 = (1568435975897 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G033082E2AtanValue.hi = q11EdgeS000G033082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082E2_exact : edge (q11EdgeS000G033082X - 2) q11EdgeS000G033082Y = q11EdgeS000G033082E2 := by
  rw [q11EdgeS000G033082E2U_exact]
  exact q11EdgeS000G033082E2AtU_exact

end Li2Lean.P0.Q11Data
end
