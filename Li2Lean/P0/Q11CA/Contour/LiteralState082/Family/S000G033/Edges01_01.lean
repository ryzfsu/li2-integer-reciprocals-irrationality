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
def q11EdgeS000G033082P01U : Rat := ((1269408196958251254743 : Rat) / 625412800917267222500)
def q11EdgeS000G033082P01LogArgument : Rat := ((1612750151311199061059497864472533879996049 : Rat) / 391141171551181324785275157472864506250000)
def q11EdgeS000G033082P01AtanArgument : Rat := ((1269408196958251254743 : Rat) / 36782887412500000000)
theorem q11EdgeS000G033082P01U_exact : q11EdgeS000G033082X - pinnedEdge 1 = q11EdgeS000G033082P01U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (12 : Int) * 1250825601834534445000) * (625412800917267222500 : Int) = (1269408196958251254743 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 1) = N3.frac (1269408196958251254743) (625412800917267222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P01U = N3.frac (1269408196958251254743) (625412800917267222500) := rfl
  have hInt9 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269408196958251254743 : Int) * 625412800917267222500 = (1269408196958251254743 : Int) * 625412800917267222500 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 1) = q11EdgeS000G033082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P01LogArgument_exact : q11EdgeS000G033082P01U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P01LogArgument := by
  have hBridge1 : q11EdgeS000G033082P01U = N3.frac (1269408196958251254743) (625412800917267222500) := rfl
  have hInt2 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269408196958251254743 : Int) * (1269408196958251254743 : Int) * (391141171551181324785275157472864506250000 : Int) = (1611397170504798410114341614472533879996049 : Int) * 625412800917267222500 * 625412800917267222500 := rfl
  have hBridge6 : (q11EdgeS000G033082P01U * q11EdgeS000G033082P01U) = N3.frac (1611397170504798410114341614472533879996049) (391141171551181324785275157472864506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01U ^ 2) = (q11EdgeS000G033082P01U * q11EdgeS000G033082P01U) := pow_two q11EdgeS000G033082P01U
  have hBridge8 : (q11EdgeS000G033082P01U ^ 2) = N3.frac (1611397170504798410114341614472533879996049) (391141171551181324785275157472864506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt10 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14713154965000000 : Int) * (14713154965000000 : Int) * (62582587448189011965644025195658321 : Int) = (216476929024104151225000000000000 : Int) * 250165120366906889 * 250165120366906889 := rfl
  have hBridge14 : (q11EdgeS000G033082Y * q11EdgeS000G033082Y) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G033082Y ^ 2) = (q11EdgeS000G033082Y * q11EdgeS000G033082Y) := pow_two q11EdgeS000G033082Y
  have hBridge16 : (q11EdgeS000G033082Y ^ 2) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := hBridge15.trans hBridge14
  have hInt17 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611397170504798410114341614472533879996049 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 391141171551181324785275157472864506250000) * (391141171551181324785275157472864506250000 : Int) = (1612750151311199061059497864472533879996049 : Int) * 391141171551181324785275157472864506250000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P01U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (1612750151311199061059497864472533879996049) (391141171551181324785275157472864506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P01LogArgument = N3.frac (1612750151311199061059497864472533879996049) (391141171551181324785275157472864506250000) := rfl
  have hInt23 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612750151311199061059497864472533879996049 : Int) * 391141171551181324785275157472864506250000 = (1612750151311199061059497864472533879996049 : Int) * 391141171551181324785275157472864506250000 := rfl
  have hBridge26 : ((q11EdgeS000G033082P01U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P01AtanArgument_exact : q11EdgeS000G033082P01U / q11EdgeS000G033082Y = q11EdgeS000G033082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P01U = N3.frac (1269408196958251254743) (625412800917267222500) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269408196958251254743 : Int) * 250165120366906889 * (36782887412500000000 : Int) = (1269408196958251254743 : Int) * 625412800917267222500 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P01U / q11EdgeS000G033082Y) = N3.frac (1269408196958251254743) (36782887412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P01AtanArgument = N3.frac (1269408196958251254743) (36782887412500000000) := rfl
  have hInt10 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269408196958251254743 : Int) * 36782887412500000000 = (1269408196958251254743 : Int) * 36782887412500000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P01U / q11EdgeS000G033082Y) = q11EdgeS000G033082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P01LogK : Int := 2
def q11EdgeS000G033082P01LogDown : Rat := ((553405463 : Rat) / 536870912)
def q11EdgeS000G033082P01LogUp : Rat := ((1133374388225 : Rat) / 1099511627776)
def q11EdgeS000G033082P01LogY : Rat := ((16534551 : Rat) / 1090276375)
theorem q11EdgeS000G033082P01LogK_exact : logRed q11EdgeS000G033082P01LogArgument = q11EdgeS000G033082P01LogK := by
  have hBridge1 : q11EdgeS000G033082P01LogArgument = N3.frac (1612750151311199061059497864472533879996049) (391141171551181324785275157472864506250000) := rfl
  have hInt2 : (391141171551181324785275157472864506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-169846678368236277781697932532612603223551 : Int) * 1612750151311199061059497864472533879996049 + (700310466299850513185265132030239653094567 : Int) * 391141171551181324785275157472864506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P01LogArgument.num = (1612750151311199061059497864472533879996049 : Int) ∧ q11EdgeS000G033082P01LogArgument.den = (391141171551181324785275157472864506250000 : Nat) := N3.canonical hInt2 (-169846678368236277781697932532612603223551) (700310466299850513185265132030239653094567) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612750151311199061059497864472533879996049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612750151311199061059497864472533879996049 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612750151311199061059497864472533879996049 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391141171551181324785275157472864506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391141171551181324785275157472864506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391141171551181324785275157472864506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612750151311199061059497864472533879996049 : Int) * 1 * (1564564686204725299141100629891458025000000 : Int) = (1612750151311199061059497864472533879996049 : Int) * 391141171551181324785275157472864506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P01LogArgument / pow2z (2 : Int)) = N3.frac (1612750151311199061059497864472533879996049) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612750151311199061059497864472533879996049 : Int) * 3 ≤ (4 : Int) * 1564564686204725299141100629891458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1420008290885304013385908926148230460011853 rfl
  have hBridge42 : (q11EdgeS000G033082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1564564686204725299141100629891458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564564686204725299141100629891458024999999 rfl
  have hInt45 : (2 : Int) * 1564564686204725299141100629891458025000000 ≤ (1612750151311199061059497864472533879996049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1709121081524146584896292333634685589988147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G033082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612750151311199061059497864472533879996049 : Int) - (Nat.log2 391141171551181324785275157472864506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G033082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G033082P01LogDown_exact : rdn (q11EdgeS000G033082P01LogArgument / pow2z q11EdgeS000G033082P01LogK) = q11EdgeS000G033082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogArgument = N3.frac (1612750151311199061059497864472533879996049) (391141171551181324785275157472864506250000) := rfl
  have hInt10 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612750151311199061059497864472533879996049 : Int) * 1 * (1564564686204725299141100629891458025000000 : Int) = (1612750151311199061059497864472533879996049 : Int) * 391141171551181324785275157472864506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P01LogArgument / pow2z q11EdgeS000G033082P01LogK) = N3.frac (1612750151311199061059497864472533879996049) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1564564686204725299141100629891458025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133374388224 : Int) * 1564564686204725299141100629891458025000000 ≤ (1612750151311199061059497864472533879996049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11712031870993094139279430014582838657024 rfl
  have hInt18 : (1612750151311199061059497864472533879996049 : Int) * 1099511627776 < ((1133374388224 : Int)+1) * 1564564686204725299141100629891458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1552852654333732205001821199876875186342975 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P01LogArgument / pow2z q11EdgeS000G033082P01LogK)) = N3.frac (1133374388224) 1099511627776 := root129_rdn_cert (1133374388224 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P01LogDown = N3.frac (553405463) (536870912) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133374388224 : Int) * 536870912 = (553405463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P01LogArgument / pow2z q11EdgeS000G033082P01LogK)) = q11EdgeS000G033082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P01LogUp_exact : rup (q11EdgeS000G033082P01LogArgument / pow2z q11EdgeS000G033082P01LogK) = q11EdgeS000G033082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogArgument = N3.frac (1612750151311199061059497864472533879996049) (391141171551181324785275157472864506250000) := rfl
  have hInt10 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1564564686204725299141100629891458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612750151311199061059497864472533879996049 : Int) * 1 * (1564564686204725299141100629891458025000000 : Int) = (1612750151311199061059497864472533879996049 : Int) * 391141171551181324785275157472864506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P01LogArgument / pow2z q11EdgeS000G033082P01LogK) = N3.frac (1612750151311199061059497864472533879996049) (1564564686204725299141100629891458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1564564686204725299141100629891458025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133374388225 : Int)-1) * 1564564686204725299141100629891458025000000 < (1612750151311199061059497864472533879996049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11712031870993094139279430014582838657023 rfl
  have hInt18 : (1612750151311199061059497864472533879996049 : Int) * 1099511627776 ≤ (1133374388225 : Int) * 1564564686204725299141100629891458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1552852654333732205001821199876875186342976 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P01LogArgument / pow2z q11EdgeS000G033082P01LogK)) = N3.frac (1133374388225) 1099511627776 := root129_rup_cert (1133374388225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P01LogUp = N3.frac (1133374388225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133374388225 : Int) * 1099511627776 = (1133374388225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P01LogArgument / pow2z q11EdgeS000G033082P01LogK)) = q11EdgeS000G033082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P01LogY_exact : logCoordinate q11EdgeS000G033082P01LogDown = q11EdgeS000G033082P01LogY := by
  have hBridge1 : q11EdgeS000G033082P01LogDown = N3.frac (553405463) (536870912) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((553405463 : Int) * 1 - (1 : Int) * 536870912) * (536870912 : Int) = (16534551 : Int) * 536870912 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P01LogDown - (1 : Rat)) = N3.frac (16534551) (536870912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((553405463 : Int) * 1 + (1 : Int) * 536870912) * (536870912 : Int) = (1090276375 : Int) * 536870912 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P01LogDown + (1 : Rat)) = N3.frac (1090276375) (536870912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16534551 : Int) * 536870912 * (1090276375 : Int) = (16534551 : Int) * 536870912 * (1090276375 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P01LogDown - (1 : Rat)) / (q11EdgeS000G033082P01LogDown + (1 : Rat))) = N3.frac (16534551) (1090276375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P01LogDown = ((q11EdgeS000G033082P01LogDown - (1 : Rat)) / (q11EdgeS000G033082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P01LogDown = N3.frac (16534551) (1090276375) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt23 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16534551 : Int) * 1090276375 = (16534551 : Int) * 1090276375 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P01LogDown = q11EdgeS000G033082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P01LogH0 : Rat := ((16614885525790302315758609945980816775508385676857018443057765777159098720684044740030469012 : Rat) / 16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375)
def q11EdgeS000G033082P01LogH1 : Rat := ((13978185142249824160739312865688147348250609627966075774557575112150886311 : Rat) / 41928768522200464768660324363883912830367099744280649310410022735595703125)
def q11EdgeS000G033082P01LogH2 : Rat := ((2351900787534210280752550755489763569388940815439998112 : Rat) / 11757572063136463026090014223833470641911800384521484375)
def q11EdgeS000G033082P01LogH3 : Rat := ((1413266619745889853838558411431952037 : Rat) / 9891096664094823774076155294677734375)
def q11EdgeS000G033082P01LogH4 : Rat := ((1188926257736862844 : Rat) / 10698323164948265625)
def q11EdgeS000G033082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P01LogP1 : Rat := ((273391376771601 : Rat) / 1188702573883140625)
def q11EdgeS000G033082P01LogP2 : Rat := ((74742844893071494821320103201 : Rat) / 1413013809156403396296593613525390625)
def q11EdgeS000G033082P01LogP3 : Rat := ((20434049269143042697916435626208807525994801 : Rat) / 1679653151876637575155716317690495805987400054931640625)
def q11EdgeS000G033082P01LogP4 : Rat := ((5586492862709743634130167557619667198469216510101290446401 : Rat) / 1996608024866688798507634493518281563350814273537173776686191558837890625)
def q11EdgeS000G033082P01LogP5 : Rat := ((1527298975060939380101787969526671517678457025344555622927889447509458001 : Rat) / 2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625)
def q11EdgeS000G033082P01LogP6 : Rat := ((417550369533765317434610719675062493992870961428030055073677308037272921495344679029601 : Rat) / 2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625)
theorem q11EdgeS000G033082P01LogH6_exact : hsum (q11EdgeS000G033082P01LogY ^ 2) 6 0 = q11EdgeS000G033082P01LogH6 := by
  have hBridge1 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt2 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge6 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge8 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P01LogH5_exact : hsum (q11EdgeS000G033082P01LogY ^ 2) 5 1 = q11EdgeS000G033082P01LogH5 := by
  have hBridge1 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt2 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge6 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge8 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273391376771601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1188702573883140625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH6)) = q11EdgeS000G033082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 5 0 q11EdgeS000G033082P01LogH6 q11EdgeS000G033082P01LogH5 q11EdgeS000G033082P01LogH6_exact hBridge32
theorem q11EdgeS000G033082P01LogH4_exact : hsum (q11EdgeS000G033082P01LogY ^ 2) 4 2 = q11EdgeS000G033082P01LogH4 := by
  have hBridge1 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt2 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge6 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge8 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogH4 = N3.frac (1188926257736862844) (10698323164948265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273391376771601 : Int) * (1 : Int) * (1188702573883140625 : Int) = (24853761524691 : Int) * 1188702573883140625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH5) = N3.frac (24853761524691) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10698323164948265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1188702573883140625 + (24853761524691 : Int) * 9) * (10698323164948265625 : Int) = (1188926257736862844 : Int) * 9 * 1188702573883140625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH5)) = N3.frac (1188926257736862844) (10698323164948265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10698323164948265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10698323164948265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1188926257736862844 : Int) * 10698323164948265625 = (1188926257736862844 : Int) * 10698323164948265625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH5)) = q11EdgeS000G033082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 4 1 q11EdgeS000G033082P01LogH5 q11EdgeS000G033082P01LogH4 q11EdgeS000G033082P01LogH5_exact hBridge32
theorem q11EdgeS000G033082P01LogH3_exact : hsum (q11EdgeS000G033082P01LogY ^ 2) 3 3 = q11EdgeS000G033082P01LogH3 := by
  have hBridge1 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt2 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge6 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge8 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogH3 = N3.frac (1413266619745889853838558411431952037) (9891096664094823774076155294677734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P01LogH4 = N3.frac (1188926257736862844) (10698323164948265625) := rfl
  have hInt19 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10698323164948265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1413013809156403396296593613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273391376771601 : Int) * (1188926257736862844 : Int) * (1413013809156403396296593613525390625 : Int) = (36115798498065363137828272365916 : Int) * 1188702573883140625 * 10698323164948265625 := rfl
  have hBridge23 : ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH4) = N3.frac (36115798498065363137828272365916) (1413013809156403396296593613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1413013809156403396296593613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9891096664094823774076155294677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1413013809156403396296593613525390625 + (36115798498065363137828272365916 : Int) * 7) * (9891096664094823774076155294677734375 : Int) = (1413266619745889853838558411431952037 : Int) * 7 * 1413013809156403396296593613525390625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH4)) = N3.frac (1413266619745889853838558411431952037) (9891096664094823774076155294677734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9891096664094823774076155294677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9891096664094823774076155294677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1413266619745889853838558411431952037 : Int) * 9891096664094823774076155294677734375 = (1413266619745889853838558411431952037 : Int) * 9891096664094823774076155294677734375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH4)) = q11EdgeS000G033082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 3 2 q11EdgeS000G033082P01LogH4 q11EdgeS000G033082P01LogH3 q11EdgeS000G033082P01LogH4_exact hBridge32
theorem q11EdgeS000G033082P01LogH2_exact : hsum (q11EdgeS000G033082P01LogY ^ 2) 2 4 = q11EdgeS000G033082P01LogH2 := by
  have hBridge1 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt2 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge6 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge8 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogH2 = N3.frac (2351900787534210280752550755489763569388940815439998112) (11757572063136463026090014223833470641911800384521484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P01LogH3 = N3.frac (1413266619745889853838558411431952037) (9891096664094823774076155294677734375) := rfl
  have hInt19 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9891096664094823774076155294677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11757572063136463026090014223833470641911800384521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273391376771601 : Int) * (1413266619745889853838558411431952037 : Int) * (11757572063136463026090014223833470641911800384521484375 : Int) = (386374906917675534547910723069441006580738535701237 : Int) * 1188702573883140625 * 9891096664094823774076155294677734375 := rfl
  have hBridge23 : ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH3) = N3.frac (386374906917675534547910723069441006580738535701237) (11757572063136463026090014223833470641911800384521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11757572063136463026090014223833470641911800384521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11757572063136463026090014223833470641911800384521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11757572063136463026090014223833470641911800384521484375 + (386374906917675534547910723069441006580738535701237 : Int) * 5) * (11757572063136463026090014223833470641911800384521484375 : Int) = (2351900787534210280752550755489763569388940815439998112 : Int) * 5 * 11757572063136463026090014223833470641911800384521484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH3)) = N3.frac (2351900787534210280752550755489763569388940815439998112) (11757572063136463026090014223833470641911800384521484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11757572063136463026090014223833470641911800384521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11757572063136463026090014223833470641911800384521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2351900787534210280752550755489763569388940815439998112 : Int) * 11757572063136463026090014223833470641911800384521484375 = (2351900787534210280752550755489763569388940815439998112 : Int) * 11757572063136463026090014223833470641911800384521484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH3)) = q11EdgeS000G033082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 2 3 q11EdgeS000G033082P01LogH3 q11EdgeS000G033082P01LogH2 q11EdgeS000G033082P01LogH3_exact hBridge32
theorem q11EdgeS000G033082P01LogH1_exact : hsum (q11EdgeS000G033082P01LogY ^ 2) 1 5 = q11EdgeS000G033082P01LogH1 := by
  have hBridge1 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt2 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge6 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge8 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogH1 = N3.frac (13978185142249824160739312865688147348250609627966075774557575112150886311) (41928768522200464768660324363883912830367099744280649310410022735595703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P01LogH2 = N3.frac (2351900787534210280752550755489763569388940815439998112) (11757572063136463026090014223833470641911800384521484375) := rfl
  have hInt19 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11757572063136463026090014223833470641911800384521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13976256174066821589553441454627970943455699914760216436803340911865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273391376771601 : Int) * (2351900787534210280752550755489763569388940815439998112 : Int) * (13976256174066821589553441454627970943455699914760216436803340911865234375 : Int) = (642989394334190395290470353392134931636571068619779251411400095217312 : Int) * 1188702573883140625 * 11757572063136463026090014223833470641911800384521484375 := rfl
  have hBridge23 : ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH2) = N3.frac (642989394334190395290470353392134931636571068619779251411400095217312) (13976256174066821589553441454627970943455699914760216436803340911865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13976256174066821589553441454627970943455699914760216436803340911865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41928768522200464768660324363883912830367099744280649310410022735595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13976256174066821589553441454627970943455699914760216436803340911865234375 + (642989394334190395290470353392134931636571068619779251411400095217312 : Int) * 3) * (41928768522200464768660324363883912830367099744280649310410022735595703125 : Int) = (13978185142249824160739312865688147348250609627966075774557575112150886311 : Int) * 3 * 13976256174066821589553441454627970943455699914760216436803340911865234375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH2)) = N3.frac (13978185142249824160739312865688147348250609627966075774557575112150886311) (41928768522200464768660324363883912830367099744280649310410022735595703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41928768522200464768660324363883912830367099744280649310410022735595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41928768522200464768660324363883912830367099744280649310410022735595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13978185142249824160739312865688147348250609627966075774557575112150886311 : Int) * 41928768522200464768660324363883912830367099744280649310410022735595703125 = (13978185142249824160739312865688147348250609627966075774557575112150886311 : Int) * 41928768522200464768660324363883912830367099744280649310410022735595703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH2)) = q11EdgeS000G033082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 1 4 q11EdgeS000G033082P01LogH2 q11EdgeS000G033082P01LogH1 q11EdgeS000G033082P01LogH2_exact hBridge32
theorem q11EdgeS000G033082P01LogH0_exact : hsum (q11EdgeS000G033082P01LogY ^ 2) 0 6 = q11EdgeS000G033082P01LogH0 := by
  have hBridge1 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt2 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge6 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge8 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P01LogH0 = N3.frac (16614885525790302315758609945980816775508385676857018443057765777159098720684044740030469012) (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P01LogH1 = N3.frac (13978185142249824160739312865688147348250609627966075774557575112150886311) (41928768522200464768660324363883912830367099744280649310410022735595703125) := rfl
  have hInt19 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41928768522200464768660324363883912830367099744280649310410022735595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (273391376771601 : Int) * (13978185142249824160739312865688147348250609627966075774557575112150886311 : Int) * (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 : Int) = (1273838426936005599002557497965200112302275180362004058958271094952894880764863321484637 : Int) * 1188702573883140625 * 41928768522200464768660324363883912830367099744280649310410022735595703125 := rfl
  have hBridge23 : ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH1) = N3.frac (1273838426936005599002557497965200112302275180362004058958271094952894880764863321484637) (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 + (1273838426936005599002557497965200112302275180362004058958271094952894880764863321484637 : Int) * 1) * (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 : Int) = (16614885525790302315758609945980816775508385676857018443057765777159098720684044740030469012 : Int) * 1 * 16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH1)) = N3.frac (16614885525790302315758609945980816775508385676857018443057765777159098720684044740030469012) (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16614885525790302315758609945980816775508385676857018443057765777159098720684044740030469012 : Int) * 16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 = (16614885525790302315758609945980816775508385676857018443057765777159098720684044740030469012 : Int) * 16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P01LogY ^ 2) * q11EdgeS000G033082P01LogH1)) = q11EdgeS000G033082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 0 5 q11EdgeS000G033082P01LogH1 q11EdgeS000G033082P01LogH0 q11EdgeS000G033082P01LogH1_exact hBridge32
theorem q11EdgeS000G033082P01LogP0_exact : (q11EdgeS000G033082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P01LogP0 := by
  have hBridge1 : q11EdgeS000G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P01LogP1_exact : (q11EdgeS000G033082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P01LogP1 := by
  have hBridge1 : q11EdgeS000G033082P01LogP1 = N3.frac (273391376771601) (1188702573883140625) := rfl
  have hBridge2 : q11EdgeS000G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt4 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge8 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge10 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (273391376771601 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1 * 1188702573883140625 := rfl
  have hBridge15 : (q11EdgeS000G033082P01LogP0 * (q11EdgeS000G033082P01LogY ^ 2)) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (273391376771601 : Int) * 1188702573883140625 = (273391376771601 : Int) * 1188702573883140625 := rfl
  have hBridge19 : (q11EdgeS000G033082P01LogP0 * (q11EdgeS000G033082P01LogY ^ 2)) = q11EdgeS000G033082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 0 q11EdgeS000G033082P01LogP0 q11EdgeS000G033082P01LogP1 q11EdgeS000G033082P01LogP0_exact hBridge19
theorem q11EdgeS000G033082P01LogP2_exact : (q11EdgeS000G033082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P01LogP2 := by
  have hBridge1 : q11EdgeS000G033082P01LogP2 = N3.frac (74742844893071494821320103201) (1413013809156403396296593613525390625) := rfl
  have hBridge2 : q11EdgeS000G033082P01LogP1 = N3.frac (273391376771601) (1188702573883140625) := rfl
  have hBridge3 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt4 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge8 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge10 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge9.trans hBridge8
  have hInt11 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1413013809156403396296593613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273391376771601 : Int) * (273391376771601 : Int) * (1413013809156403396296593613525390625 : Int) = (74742844893071494821320103201 : Int) * 1188702573883140625 * 1188702573883140625 := rfl
  have hBridge15 : (q11EdgeS000G033082P01LogP1 * (q11EdgeS000G033082P01LogY ^ 2)) = N3.frac (74742844893071494821320103201) (1413013809156403396296593613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1413013809156403396296593613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1413013809156403396296593613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74742844893071494821320103201 : Int) * 1413013809156403396296593613525390625 = (74742844893071494821320103201 : Int) * 1413013809156403396296593613525390625 := rfl
  have hBridge19 : (q11EdgeS000G033082P01LogP1 * (q11EdgeS000G033082P01LogY ^ 2)) = q11EdgeS000G033082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 1 q11EdgeS000G033082P01LogP1 q11EdgeS000G033082P01LogP2 q11EdgeS000G033082P01LogP1_exact hBridge19
theorem q11EdgeS000G033082P01LogP3_exact : (q11EdgeS000G033082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P01LogP3 := by
  have hBridge1 : q11EdgeS000G033082P01LogP3 = N3.frac (20434049269143042697916435626208807525994801) (1679653151876637575155716317690495805987400054931640625) := rfl
  have hBridge2 : q11EdgeS000G033082P01LogP2 = N3.frac (74742844893071494821320103201) (1413013809156403396296593613525390625) := rfl
  have hBridge3 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt4 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge8 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge10 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge9.trans hBridge8
  have hInt11 : (1413013809156403396296593613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1679653151876637575155716317690495805987400054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74742844893071494821320103201 : Int) * (273391376771601 : Int) * (1679653151876637575155716317690495805987400054931640625 : Int) = (20434049269143042697916435626208807525994801 : Int) * 1413013809156403396296593613525390625 * 1188702573883140625 := rfl
  have hBridge15 : (q11EdgeS000G033082P01LogP2 * (q11EdgeS000G033082P01LogY ^ 2)) = N3.frac (20434049269143042697916435626208807525994801) (1679653151876637575155716317690495805987400054931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1679653151876637575155716317690495805987400054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1679653151876637575155716317690495805987400054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20434049269143042697916435626208807525994801 : Int) * 1679653151876637575155716317690495805987400054931640625 = (20434049269143042697916435626208807525994801 : Int) * 1679653151876637575155716317690495805987400054931640625 := rfl
  have hBridge19 : (q11EdgeS000G033082P01LogP2 * (q11EdgeS000G033082P01LogY ^ 2)) = q11EdgeS000G033082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 2 q11EdgeS000G033082P01LogP2 q11EdgeS000G033082P01LogP3 q11EdgeS000G033082P01LogP2_exact hBridge19
theorem q11EdgeS000G033082P01LogP4_exact : (q11EdgeS000G033082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P01LogP4 := by
  have hBridge1 : q11EdgeS000G033082P01LogP4 = N3.frac (5586492862709743634130167557619667198469216510101290446401) (1996608024866688798507634493518281563350814273537173776686191558837890625) := rfl
  have hBridge2 : q11EdgeS000G033082P01LogP3 = N3.frac (20434049269143042697916435626208807525994801) (1679653151876637575155716317690495805987400054931640625) := rfl
  have hBridge3 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt4 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge8 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge10 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge9.trans hBridge8
  have hInt11 : (1679653151876637575155716317690495805987400054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1996608024866688798507634493518281563350814273537173776686191558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20434049269143042697916435626208807525994801 : Int) * (273391376771601 : Int) * (1996608024866688798507634493518281563350814273537173776686191558837890625 : Int) = (5586492862709743634130167557619667198469216510101290446401 : Int) * 1679653151876637575155716317690495805987400054931640625 * 1188702573883140625 := rfl
  have hBridge15 : (q11EdgeS000G033082P01LogP3 * (q11EdgeS000G033082P01LogY ^ 2)) = N3.frac (5586492862709743634130167557619667198469216510101290446401) (1996608024866688798507634493518281563350814273537173776686191558837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1996608024866688798507634493518281563350814273537173776686191558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996608024866688798507634493518281563350814273537173776686191558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5586492862709743634130167557619667198469216510101290446401 : Int) * 1996608024866688798507634493518281563350814273537173776686191558837890625 = (5586492862709743634130167557619667198469216510101290446401 : Int) * 1996608024866688798507634493518281563350814273537173776686191558837890625 := rfl
  have hBridge19 : (q11EdgeS000G033082P01LogP3 * (q11EdgeS000G033082P01LogY ^ 2)) = q11EdgeS000G033082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 3 q11EdgeS000G033082P01LogP3 q11EdgeS000G033082P01LogP4 q11EdgeS000G033082P01LogP3_exact hBridge19
theorem q11EdgeS000G033082P01LogP5_exact : (q11EdgeS000G033082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P01LogP5 := by
  have hBridge1 : q11EdgeS000G033082P01LogP5 = N3.frac (1527298975060939380101787969526671517678457025344555622927889447509458001) (2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625) := rfl
  have hBridge2 : q11EdgeS000G033082P01LogP4 = N3.frac (5586492862709743634130167557619667198469216510101290446401) (1996608024866688798507634493518281563350814273537173776686191558837890625) := rfl
  have hBridge3 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt4 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge8 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge10 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge9.trans hBridge8
  have hInt11 : (1996608024866688798507634493518281563350814273537173776686191558837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5586492862709743634130167557619667198469216510101290446401 : Int) * (273391376771601 : Int) * (2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625 : Int) = (1527298975060939380101787969526671517678457025344555622927889447509458001 : Int) * 1996608024866688798507634493518281563350814273537173776686191558837890625 * 1188702573883140625 := rfl
  have hBridge15 : (q11EdgeS000G033082P01LogP4 * (q11EdgeS000G033082P01LogY ^ 2)) = N3.frac (1527298975060939380101787969526671517678457025344555622927889447509458001) (2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1527298975060939380101787969526671517678457025344555622927889447509458001 : Int) * 2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625 = (1527298975060939380101787969526671517678457025344555622927889447509458001 : Int) * 2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625 := rfl
  have hBridge19 : (q11EdgeS000G033082P01LogP4 * (q11EdgeS000G033082P01LogY ^ 2)) = q11EdgeS000G033082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 4 q11EdgeS000G033082P01LogP4 q11EdgeS000G033082P01LogP5 q11EdgeS000G033082P01LogP4_exact hBridge19
theorem q11EdgeS000G033082P01LogP6_exact : (q11EdgeS000G033082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P01LogP6 := by
  have hBridge1 : q11EdgeS000G033082P01LogP6 = N3.frac (417550369533765317434610719675062493992870961428030055073677308037272921495344679029601) (2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625) := rfl
  have hBridge2 : q11EdgeS000G033082P01LogP5 = N3.frac (1527298975060939380101787969526671517678457025344555622927889447509458001) (2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625) := rfl
  have hBridge3 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hInt4 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge8 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge10 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge9.trans hBridge8
  have hInt11 : (2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1527298975060939380101787969526671517678457025344555622927889447509458001 : Int) * (273391376771601 : Int) * (2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625 : Int) = (417550369533765317434610719675062493992870961428030055073677308037272921495344679029601 : Int) * 2373373098194766615737086769783264510770869057382379491285543929437735117971897125244140625 * 1188702573883140625 := rfl
  have hBridge15 : (q11EdgeS000G033082P01LogP5 * (q11EdgeS000G033082P01LogY ^ 2)) = N3.frac (417550369533765317434610719675062493992870961428030055073677308037272921495344679029601) (2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (417550369533765317434610719675062493992870961428030055073677308037272921495344679029601 : Int) * 2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625 = (417550369533765317434610719675062493992870961428030055073677308037272921495344679029601 : Int) * 2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625 := rfl
  have hBridge19 : (q11EdgeS000G033082P01LogP5 * (q11EdgeS000G033082P01LogY ^ 2)) = q11EdgeS000G033082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01LogY ^ 2) 5 q11EdgeS000G033082P01LogP5 q11EdgeS000G033082P01LogP6 q11EdgeS000G033082P01LogP5_exact hBridge19
def q11EdgeS000G033082P01LogPositive : QI := ⟨((778799271227 : Rat) / 549755813888), ((194699817807 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082P01LogPositive_exact : logPos q11EdgeS000G033082P01LogArgument q11EdgeS000G033082P01LogK = q11EdgeS000G033082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P01LogArgument q11EdgeS000G033082P01LogK q11EdgeS000G033082P01LogDown q11EdgeS000G033082P01LogUp q11EdgeS000G033082P01LogY q11EdgeS000G033082P01LogH0 q11EdgeS000G033082P01LogP6 q11EdgeS000G033082P01LogPositive
    q11EdgeS000G033082P01LogDown_exact q11EdgeS000G033082P01LogUp_exact q11EdgeS000G033082P01LogY_exact q11EdgeS000G033082P01LogH0_exact q11EdgeS000G033082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P01LogDown = N3.frac (553405463) (536870912) := rfl
  have hBridge5 : q11EdgeS000G033082P01LogUp = N3.frac (1133374388225) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P01LogY = N3.frac (16534551) (1090276375) := rfl
  have hBridge7 : q11EdgeS000G033082P01LogH0 = N3.frac (16614885525790302315758609945980816775508385676857018443057765777159098720684044740030469012) (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375) := rfl
  have hBridge8 : q11EdgeS000G033082P01LogP6 = N3.frac (417550369533765317434610719675062493992870961428030055073677308037272921495344679029601) (2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (536870912 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536870911 rfl
  have hInt11 : (0 : Int) * 536870912 < (553405463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553405462 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1090276375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090276374 rfl
  have hInt15 : (0 : Int) * 1090276375 ≤ (16534551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16534551 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G033082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16534551 : Int) * (16614885525790302315758609945980816775508385676857018443057765777159098720684044740030469012 : Int) * (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 : Int) = (274719672085341568945328839840927059996298953901661891154679224188491752911185092640315531432833612 : Int) * 1090276375 * 16613611687363366310159607388482851575396083401676656438998807506064145825803279876708984375 := rfl
  have hBridge21 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0) = N3.frac (274719672085341568945328839840927059996298953901661891154679224188491752911185092640315531432833612) (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (274719672085341568945328839840927059996298953901661891154679224188491752911185092640315531432833612 : Int) * (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 : Int) = (549439344170683137890657679681854119992597907803323782309358448376983505822370185280631062865667224 : Int) * 1 * 18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) = N3.frac (549439344170683137890657679681854119992597907803323782309358448376983505822370185280631062865667224) (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3075925553307088592839894004583197254394895967161279280907707169296980488418408193530275695593445561826229095458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16534551 : Int) * (417550369533765317434610719675062493992870961428030055073677308037272921495344679029601 : Int) * (3075925553307088592839894004583197254394895967161279280907707169296980488418408193530275695593445561826229095458984375 : Int) = (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151 : Int) * 1090276375 * 2821234710609122932559089895516810821838541596539023677283392634548263497334249945139163173735141754150390625 := rfl
  have hBridge31 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) = N3.frac (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151) (3075925553307088592839894004583197254394895967161279280907707169296980488418408193530275695593445561826229095458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1090276375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16534551 : Int) * (16534551 : Int) * (1188702573883140625 : Int) = (273391376771601 : Int) * 1090276375 * 1090276375 := rfl
  have hBridge36 : (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) = N3.frac (273391376771601) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G033082P01LogY ^ 2) = (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogY) := pow_two q11EdgeS000G033082P01LogY
  have hBridge38 : (q11EdgeS000G033082P01LogY ^ 2) = N3.frac (273391376771601) (1188702573883140625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1188702573883140625 - (273391376771601 : Int) * 1) * (1188702573883140625 : Int) = (1188429182506369024 : Int) * 1 * 1188702573883140625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2)) = N3.frac (1188429182506369024) (1188702573883140625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3075925553307088592839894004583197254394895967161279280907707169296980488418408193530275695593445561826229095458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1188702573883140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3075218116863068371416104834931852141588810632620436385861705467331528877182535218123250000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1188429182506369024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151 : Int) * 1188702573883140625 * (3075218116863068371416104834931852141588810632620436385861705467331528877182535218123250000000000000000000000000000000 : Int) = (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151 : Int) * 3075925553307088592839894004583197254394895967161279280907707169296980488418408193530275695593445561826229095458984375 * (1188429182506369024 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))) = N3.frac (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151) (3075218116863068371416104834931852141588810632620436385861705467331528877182535218123250000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3075218116863068371416104834931852141588810632620436385861705467331528877182535218123250000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151 : Int) * (1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000 : Int) = (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151 : Int) * 1 * 3075218116863068371416104834931852141588810632620436385861705467331528877182535218123250000000000000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2)))) = N3.frac (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151) (1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G033082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G033082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G033082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G033082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133374388225 : Int) * 536870912 - (553405463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 536870912 := rfl
  have hBridge70 : (q11EdgeS000G033082P01LogUp - q11EdgeS000G033082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133374388224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (553405463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 536870912 * (1133374388224 : Int) = (1 : Int) * 1099511627776 * (553405463 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G033082P01LogUp - q11EdgeS000G033082P01LogDown) / q11EdgeS000G033082P01LogDown) = N3.frac (1) (1133374388224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((549439344170683137890657679681854119992597907803323782309358448376983505822370185280631062865667224 : Int) * 1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000 - (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151 : Int) * 18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625) * (10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 : Int) = (326484875314800247199699882771475955800326963117555796475288203446875963940963539567359366293094209744944706685125631 : Int) * 18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 * 1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) = N3.frac (326484875314800247199699882771475955800326963117555796475288203446875963940963539567359366293094209744944706685125631) (10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G033082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((326484875314800247199699882771475955800326963117555796475288203446875963940963539567359366293094209744944706685125631 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000) * (10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 : Int) = (15247536246488301981561143785761447286404820232717540880755007665339180632628362618592585693141753860786461456685125631 : Int) * 10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) + ((q11EdgeS000G033082P01LogK : Rat) * L2.lo)) = N3.frac (15247536246488301981561143785761447286404820232717540880755007665339180632628362618592585693141753860786461456685125631) (10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((549439344170683137890657679681854119992597907803323782309358448376983505822370185280631062865667224 : Int) * 1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000 + (6904007880124888863153760109614024235112318548150795775148526207284999021383772857993568244151 : Int) * 18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625) * (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Int) = (65296975062960049439959307776359540848882223151818078562915955181310015016363123786852271255878716512991323328108749 : Int) * 18113428326156164328437942414938300165285881000377693904432028477034407428428181447088718414306640625 * 1537609058431534185708052417465926070794405316310218192930852733665764438591267609061625000000000000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) = N3.frac (65296975062960049439959307776359540848882223151818078562915955181310015016363123786852271255878716512991323328108749) (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133374388224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((65296975062960049439959307776359540848882223151818078562915955181310015016363123786852271255878716512991323328108749 : Int) * 1133374388224 + (1 : Int) * 2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000) * (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Int) = (65296975064859380062012060393045155239450857455229559358501159257663386885596606867219422134784966512991323328108749 : Int) * 2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 * 1133374388224 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) + ((q11EdgeS000G033082P01LogUp - q11EdgeS000G033082P01LogDown) / q11EdgeS000G033082P01LogDown)) = N3.frac (65296975064859380062012060393045155239450857455229559358501159257663386885596606867219422134784966512991323328108749) (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G033082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((65296975064859380062012060393045155239450857455229559358501159257663386885596606867219422134784966512991323328108749 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000) * (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Int) = (3049507249299559726938606146354647717080332058144131169212669386521792931563282810326528827932572446026667223328108749 : Int) * 2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) + ((q11EdgeS000G033082P01LogUp - q11EdgeS000G033082P01LogDown) / q11EdgeS000G033082P01LogDown)) + ((q11EdgeS000G033082P01LogK : Rat) * L2.hi)) = N3.frac (3049507249299559726938606146354647717080332058144131169212669386521792931563282810326528827932572446026667223328108749) (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557598542454 : Int) * 10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 ≤ (15247536246488301981561143785761447286404820232717540880755007665339180632628362618592585693141753860786461456685125631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10739306418986117643252856949787398890389671516093299424626930885056321547783658977964776984854731782946599627869126656 rfl
  have hInt114 : (15247536246488301981561143785761447286404820232717540880755007665339180632628362618592585693141753860786461456685125631 : Int) * 1099511627776 < ((1557598542454 : Int)+1) * 10763263409020739299956366922261482495560837214171527350515969135660351070138873263431375000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23956990034621656703509972474083605171165698078227925889038250604029522355214285466598015145268217053400372130873343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) + ((q11EdgeS000G033082P01LogK : Rat) * L2.lo))) = N3.frac (1557598542454) 1099511627776 := root129_rdn_cert (1557598542454 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557598542456 : Int)-1) * 2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 < (3049507249299559726938606146354647717080332058144131169212669386521792931563282810326528827932572446026667223328108749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2083544710686088552625314495427008890031205177311929915434062924774357225025783292627021901826782225754970748537012223 rfl
  have hInt118 : (3049507249299559726938606146354647717080332058144131169212669386521792931563282810326528827932572446026667223328108749 : Int) * 1099511627776 ≤ (1557598542456 : Int) * 2152652681804147859991273384452296499112167442834305470103193827132070214027774652686275000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69107971118059307365958889025287609080962265522375554669130902357712989001991360059253098173217774245029251462987776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) + ((q11EdgeS000G033082P01LogUp - q11EdgeS000G033082P01LogDown) / q11EdgeS000G033082P01LogDown)) + ((q11EdgeS000G033082P01LogK : Rat) * L2.hi))) = N3.frac (1557598542456) 1099511627776 := root129_rup_cert (1557598542456 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G033082P01LogPositive.lo = N3.frac (778799271227) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G033082P01LogPositive.hi = N3.frac (194699817807) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557598542454 : Int) * 549755813888 = (778799271227 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) + ((q11EdgeS000G033082P01LogK : Rat) * L2.lo))) = q11EdgeS000G033082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557598542456 : Int) * 137438953472 = (194699817807 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P01LogY * q11EdgeS000G033082P01LogP6) / ((1 : Rat) - (q11EdgeS000G033082P01LogY ^ 2))))) + ((q11EdgeS000G033082P01LogUp - q11EdgeS000G033082P01LogDown) / q11EdgeS000G033082P01LogDown)) + ((q11EdgeS000G033082P01LogK : Rat) * L2.hi))) = q11EdgeS000G033082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G033082P01LogValue : QI := ⟨((778799271227 : Rat) / 549755813888), ((194699817807 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082P01LogValue_exact : logI q11EdgeS000G033082P01LogArgument = q11EdgeS000G033082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P01LogArgument q11EdgeS000G033082P01LogK q11EdgeS000G033082P01LogPositive q11EdgeS000G033082P01LogValue q11EdgeS000G033082P01LogK_exact q11EdgeS000G033082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P01LogArgument = N3.frac (1612750151311199061059497864472533879996049) (391141171551181324785275157472864506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391141171551181324785275157472864506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391141171551181324785275157472864506249999 rfl
  have hInt7 : (0 : Int) * 391141171551181324785275157472864506250000 < (1612750151311199061059497864472533879996049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612750151311199061059497864472533879996048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P01LogPositive.lo = N3.frac (778799271227) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G033082P01LogPositive.hi = N3.frac (194699817807) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G033082P01LogValue.lo = N3.frac (778799271227) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G033082P01LogValue.hi = N3.frac (194699817807) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (778799271227 : Int) * 549755813888 = (778799271227 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G033082P01LogPositive.lo = q11EdgeS000G033082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194699817807 : Int) * 137438953472 = (194699817807 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G033082P01LogPositive.hi = q11EdgeS000G033082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P01AtanMagnitude : Rat := ((1269408196958251254743 : Rat) / 36782887412500000000)
def q11EdgeS000G033082P01AtanReduced : Rat := ((36782887412500000000 : Rat) / 1269408196958251254743)
def q11EdgeS000G033082P01AtanRatio : Rat := ((36782887412500000000 : Rat) / 1269408196958251254743)
def q11EdgeS000G033082P01AtanDown : Rat := ((15929947715 : Rat) / 549755813888)
def q11EdgeS000G033082P01AtanUp : Rat := ((31859895431 : Rat) / 1099511627776)
def q11EdgeS000G033082P01AtanIndex : Nat := 0
theorem q11EdgeS000G033082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P01AtanArgument = q11EdgeS000G033082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P01AtanArgument = N3.frac (1269408196958251254743) (36782887412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36782887412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36782887412499999999 rfl
  have hInt5 : (0 : Int) * 36782887412500000000 ≤ (1269408196958251254743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269408196958251254743 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P01AtanMagnitude = N3.frac (1269408196958251254743) (36782887412500000000) := rfl
  have hInt8 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269408196958251254743 : Int) * 36782887412500000000 = (1269408196958251254743 : Int) * 36782887412500000000 := rfl
  have hBridge11 : q11EdgeS000G033082P01AtanArgument = q11EdgeS000G033082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P01AtanMagnitude = q11EdgeS000G033082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P01AtanMagnitude = N3.frac (1269408196958251254743) (36782887412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36782887412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36782887412499999999 rfl
  have hInt5 : (1 : Int) * 36782887412500000000 < (1269408196958251254743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1232625309545751254742 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 36782887412500000000 * (1269408196958251254743 : Int) = (36782887412500000000 : Int) * 1 * (1269408196958251254743 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P01AtanMagnitude) = N3.frac (36782887412500000000) (1269408196958251254743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P01AtanReduced = N3.frac (36782887412500000000) (1269408196958251254743) := rfl
  have hInt14 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (36782887412500000000 : Int) * 1269408196958251254743 = (36782887412500000000 : Int) * 1269408196958251254743 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P01AtanMagnitude) = q11EdgeS000G033082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P01AtanIndex_exact : atIdx q11EdgeS000G033082P01AtanReduced = q11EdgeS000G033082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P01AtanReduced = N3.frac (36782887412500000000) (1269408196958251254743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269408196958251254743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269408196958251254742 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (36782887412500000000 : Int) * 8 < (1 : Int) * 1269408196958251254743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 975145097658251254742 rfl
  have hBridge13 : q11EdgeS000G033082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P01AtanIndex]
theorem q11EdgeS000G033082P01AtanRatio_exact : (q11EdgeS000G033082P01AtanReduced - (q11EdgeS000G033082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P01AtanReduced * ((q11EdgeS000G033082P01AtanIndex : Rat) / 4)) = q11EdgeS000G033082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P01AtanReduced = N3.frac (36782887412500000000) (1269408196958251254743) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((36782887412500000000 : Int) * 1 - (0 : Int) * 1269408196958251254743) * (1269408196958251254743 : Int) = (36782887412500000000 : Int) * 1269408196958251254743 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P01AtanReduced - ((q11EdgeS000G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (36782887412500000000) (1269408196958251254743) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36782887412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269408196958251254743 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P01AtanReduced * ((q11EdgeS000G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P01AtanReduced * ((q11EdgeS000G033082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (36782887412500000000 : Int) * 1 * (1269408196958251254743 : Int) = (36782887412500000000 : Int) * 1269408196958251254743 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P01AtanReduced - ((q11EdgeS000G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P01AtanReduced * ((q11EdgeS000G033082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (36782887412500000000) (1269408196958251254743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P01AtanRatio = N3.frac (36782887412500000000) (1269408196958251254743) := rfl
  have hInt35 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269408196958251254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (36782887412500000000 : Int) * 1269408196958251254743 = (36782887412500000000 : Int) * 1269408196958251254743 := rfl
  have hBridge38 : ((q11EdgeS000G033082P01AtanReduced - ((q11EdgeS000G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P01AtanReduced * ((q11EdgeS000G033082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P01AtanDown_exact : rdn q11EdgeS000G033082P01AtanRatio = q11EdgeS000G033082P01AtanDown := by
  have hBridge1 : q11EdgeS000G033082P01AtanRatio = N3.frac (36782887412500000000) (1269408196958251254743) := rfl
  have hInt2 : 0 < (1269408196958251254743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31859895430 : Int) * 1269408196958251254743 ≤ (36782887412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144486717821728475510 rfl
  have hInt4 : (36782887412500000000 : Int) * 1099511627776 < ((31859895430 : Int)+1) * 1269408196958251254743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124921479136522779232 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P01AtanRatio) = N3.frac (31859895430) 1099511627776 := root129_rdn_cert (31859895430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31859895430 : Int) * 549755813888 = (15929947715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P01AtanRatio) = q11EdgeS000G033082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P01AtanUp_exact : rup q11EdgeS000G033082P01AtanRatio = q11EdgeS000G033082P01AtanUp := by
  have hBridge1 : q11EdgeS000G033082P01AtanRatio = N3.frac (36782887412500000000) (1269408196958251254743) := rfl
  have hInt2 : 0 < (1269408196958251254743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31859895431 : Int)-1) * 1269408196958251254743 < (36782887412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144486717821728475509 rfl
  have hInt4 : (36782887412500000000 : Int) * 1099511627776 ≤ (31859895431 : Int) * 1269408196958251254743 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1124921479136522779233 rfl
  have hBridge5 : (rup q11EdgeS000G033082P01AtanRatio) = N3.frac (31859895431) 1099511627776 := root129_rup_cert (31859895431 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P01AtanUp = N3.frac (31859895431) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31859895431 : Int) * 1099511627776 = (31859895431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P01AtanRatio) = q11EdgeS000G033082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P01AtanH0 : Rat := ((158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387 : Rat) / (63 * 2 ^ 390))
def q11EdgeS000G033082P01AtanH1 : Rat := ((175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101 : Rat) / (63 * 2 ^ 312))
def q11EdgeS000G033082P01AtanH2 : Rat := ((1738197673095649926708955646424637138974915001012722689173843362122434967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G033082P01AtanH3 : Rat := ((821558173190503061937496854112851362235846888749 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G033082P01AtanH4 : Rat := ((302023830439309684268269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G033082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P01AtanP1 : Rat := ((253763234202633721225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G033082P01AtanP2 : Rat := ((64395779032980732872081308277491015500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G033082P01AtanP3 : Rat := ((16341281156407339769945179005044606906417128398645800063265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G033082P01AtanP4 : Rat := ((4146816357264480971664895136515948798872077599998237504067913318568104019375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G033082P01AtanP5 : Rat := ((1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G033082P01AtanP6 : Rat := ((267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G033082P01AtanH6_exact : hsum (-q11EdgeS000G033082P01AtanDown ^ 2) 6 0 = q11EdgeS000G033082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge8 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (-253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P01AtanH5_exact : hsum (-q11EdgeS000G033082P01AtanDown ^ 2) 5 1 = q11EdgeS000G033082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge8 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (-253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-253763234202633721225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH6)) = q11EdgeS000G033082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P01AtanDown ^ 2) 5 0 q11EdgeS000G033082P01AtanH6 q11EdgeS000G033082P01AtanH5 q11EdgeS000G033082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_92b54b4df4fa84f3 : q11EdgeS000G033082P01AtanH4 = N3.frac (302023830439309684268269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanH4_exact : hsum (-q11EdgeS000G033082P01AtanDown ^ 2) 4 2 = q11EdgeS000G033082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge8 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (-253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P01AtanH4 = N3.frac (302023830439309684268269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_92b54b4df4fa84f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-253763234202633721225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-23069384927512156475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH5) = N3.frac (-23069384927512156475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-23069384927512156475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302023830439309684268269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH5)) = N3.frac (302023830439309684268269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302023830439309684268269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302023830439309684268269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH5)) = q11EdgeS000G033082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P01AtanDown ^ 2) 4 1 q11EdgeS000G033082P01AtanH5 q11EdgeS000G033082P01AtanH4 q11EdgeS000G033082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_06d461739f956ffc : q11EdgeS000G033082P01AtanH3 = N3.frac (821558173190503061937496854112851362235846888749) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanH3_exact : hsum (-q11EdgeS000G033082P01AtanDown ^ 2) 3 3 = q11EdgeS000G033082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge8 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (-253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P01AtanH3 = N3.frac (821558173190503061937496854112851362235846888749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06d461739f956ffc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P01AtanH4 = N3.frac (302023830439309684268269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_92b54b4df4fa84f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-253763234202633721225 : Int) * (302023830439309684268269 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-76642544018547078867980612865405188659309525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH4) = N3.frac (-76642544018547078867980612865405188659309525) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-76642544018547078867980612865405188659309525 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821558173190503061937496854112851362235846888749 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH4)) = N3.frac (821558173190503061937496854112851362235846888749) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821558173190503061937496854112851362235846888749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821558173190503061937496854112851362235846888749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH4)) = q11EdgeS000G033082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P01AtanDown ^ 2) 3 2 q11EdgeS000G033082P01AtanH4 q11EdgeS000G033082P01AtanH3 q11EdgeS000G033082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_984ba1d942a83747 : q11EdgeS000G033082P01AtanH2 = N3.frac (1738197673095649926708955646424637138974915001012722689173843362122434967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanH2_exact : hsum (-q11EdgeS000G033082P01AtanDown ^ 2) 2 4 = q11EdgeS000G033082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge8 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (-253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P01AtanH2 = N3.frac (1738197673095649926708955646424637138974915001012722689173843362122434967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_984ba1d942a83747
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P01AtanH3 = N3.frac (821558173190503061937496854112851362235846888749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06d461739f956ffc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-253763234202633721225 : Int) * (821558173190503061937496854112851362235846888749 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-208481259114429544920566173834655008552891994842944545422548454997525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH3) = N3.frac (-208481259114429544920566173834655008552891994842944545422548454997525) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-208481259114429544920566173834655008552891994842944545422548454997525 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738197673095649926708955646424637138974915001012722689173843362122434967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH3)) = N3.frac (1738197673095649926708955646424637138974915001012722689173843362122434967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738197673095649926708955646424637138974915001012722689173843362122434967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738197673095649926708955646424637138974915001012722689173843362122434967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH3)) = q11EdgeS000G033082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P01AtanDown ^ 2) 2 3 q11EdgeS000G033082P01AtanH3 q11EdgeS000G033082P01AtanH2 q11EdgeS000G033082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6bc3124dbd02c06b : q11EdgeS000G033082P01AtanH1 = N3.frac (175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanH1_exact : hsum (-q11EdgeS000G033082P01AtanDown ^ 2) 1 5 = q11EdgeS000G033082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge8 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (-253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P01AtanH1 = N3.frac (175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6bc3124dbd02c06b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P01AtanH2 = N3.frac (1738197673095649926708955646424637138974915001012722689173843362122434967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_984ba1d942a83747
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-253763234202633721225 : Int) * (1738197673095649926708955646424637138974915001012722689173843362122434967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-88218132641648875891507034321642131566256293104585258666642784371581420516547497884254014915 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH2) = N3.frac (-88218132641648875891507034321642131566256293104585258666642784371581420516547497884254014915) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-88218132641648875891507034321642131566256293104585258666642784371581420516547497884254014915 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH2)) = N3.frac (175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH2)) = q11EdgeS000G033082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P01AtanDown ^ 2) 1 4 q11EdgeS000G033082P01AtanH2 q11EdgeS000G033082P01AtanH1 q11EdgeS000G033082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e3e0ed7a85cc4e3d : q11EdgeS000G033082P01AtanH0 = N3.frac (158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanH0_exact : hsum (-q11EdgeS000G033082P01AtanDown ^ 2) 0 6 = q11EdgeS000G033082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge8 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (-253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P01AtanH0 = N3.frac (158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3e0ed7a85cc4e3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P01AtanH1 = N3.frac (175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6bc3124dbd02c06b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-253763234202633721225 : Int) * (175129468407745506320575117299899429769436849056464587276051614107294880459926622621186854679101 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-44441420307337466212494130064461720973667664947774834770596157808967296748883255205036404193834057862313538867618725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH1) = N3.frac (-44441420307337466212494130064461720973667664947774834770596157808967296748883255205036404193834057862313538867618725) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-44441420307337466212494130064461720973667664947774834770596157808967296748883255205036404193834057862313538867618725 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH1)) = N3.frac (158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P01AtanDown ^ 2)) * q11EdgeS000G033082P01AtanH1)) = q11EdgeS000G033082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P01AtanDown ^ 2) 0 5 q11EdgeS000G033082P01AtanH1 q11EdgeS000G033082P01AtanH0 q11EdgeS000G033082P01AtanH1_exact hBridge33
theorem q11EdgeS000G033082P01AtanP0_exact : (q11EdgeS000G033082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8bc76bf7ab03616 : q11EdgeS000G033082P01AtanP1 = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanP1_exact : (q11EdgeS000G033082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P01AtanP1 = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8bc76bf7ab03616
  have hBridge2 : q11EdgeS000G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge10 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (253763234202633721225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P01AtanP0 * (q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253763234202633721225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (253763234202633721225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P01AtanP0 * (q11EdgeS000G033082P01AtanDown ^ 2)) = q11EdgeS000G033082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01AtanDown ^ 2) 0 q11EdgeS000G033082P01AtanP0 q11EdgeS000G033082P01AtanP1 q11EdgeS000G033082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae108b4efcd7110d : q11EdgeS000G033082P01AtanP2 = N3.frac (64395779032980732872081308277491015500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanP2_exact : (q11EdgeS000G033082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P01AtanP2 = N3.frac (64395779032980732872081308277491015500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae108b4efcd7110d
  have hBridge2 : q11EdgeS000G033082P01AtanP1 = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8bc76bf7ab03616
  have hBridge3 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge10 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253763234202633721225 : Int) * (253763234202633721225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (64395779032980732872081308277491015500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P01AtanP1 * (q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (64395779032980732872081308277491015500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64395779032980732872081308277491015500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (64395779032980732872081308277491015500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P01AtanP1 * (q11EdgeS000G033082P01AtanDown ^ 2)) = q11EdgeS000G033082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01AtanDown ^ 2) 1 q11EdgeS000G033082P01AtanP1 q11EdgeS000G033082P01AtanP2 q11EdgeS000G033082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0ab00e6411489383 : q11EdgeS000G033082P01AtanP3 = N3.frac (16341281156407339769945179005044606906417128398645800063265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanP3_exact : (q11EdgeS000G033082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P01AtanP3 = N3.frac (16341281156407339769945179005044606906417128398645800063265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ab00e6411489383
  have hBridge2 : q11EdgeS000G033082P01AtanP2 = N3.frac (64395779032980732872081308277491015500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae108b4efcd7110d
  have hBridge3 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge10 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64395779032980732872081308277491015500625 : Int) * (253763234202633721225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (16341281156407339769945179005044606906417128398645800063265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P01AtanP2 * (q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (16341281156407339769945179005044606906417128398645800063265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16341281156407339769945179005044606906417128398645800063265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (16341281156407339769945179005044606906417128398645800063265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P01AtanP2 * (q11EdgeS000G033082P01AtanDown ^ 2)) = q11EdgeS000G033082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01AtanDown ^ 2) 2 q11EdgeS000G033082P01AtanP2 q11EdgeS000G033082P01AtanP3 q11EdgeS000G033082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a21f10e7910623af : q11EdgeS000G033082P01AtanP4 = N3.frac (4146816357264480971664895136515948798872077599998237504067913318568104019375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanP4_exact : (q11EdgeS000G033082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P01AtanP4 = N3.frac (4146816357264480971664895136515948798872077599998237504067913318568104019375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a21f10e7910623af
  have hBridge2 : q11EdgeS000G033082P01AtanP3 = N3.frac (16341281156407339769945179005044606906417128398645800063265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ab00e6411489383
  have hBridge3 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge10 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16341281156407339769945179005044606906417128398645800063265625 : Int) * (253763234202633721225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4146816357264480971664895136515948798872077599998237504067913318568104019375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P01AtanP3 * (q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (4146816357264480971664895136515948798872077599998237504067913318568104019375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4146816357264480971664895136515948798872077599998237504067913318568104019375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4146816357264480971664895136515948798872077599998237504067913318568104019375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P01AtanP3 * (q11EdgeS000G033082P01AtanDown ^ 2)) = q11EdgeS000G033082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01AtanDown ^ 2) 3 q11EdgeS000G033082P01AtanP3 q11EdgeS000G033082P01AtanP4 q11EdgeS000G033082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fafe2d88a466b7d : q11EdgeS000G033082P01AtanP5 = N3.frac (1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanP5_exact : (q11EdgeS000G033082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P01AtanP5 = N3.frac (1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2fafe2d88a466b7d
  have hBridge2 : q11EdgeS000G033082P01AtanP4 = N3.frac (4146816357264480971664895136515948798872077599998237504067913318568104019375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a21f10e7910623af
  have hBridge3 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge10 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4146816357264480971664895136515948798872077599998237504067913318568104019375390625 : Int) * (253763234202633721225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P01AtanP4 * (q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P01AtanP4 * (q11EdgeS000G033082P01AtanDown ^ 2)) = q11EdgeS000G033082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01AtanDown ^ 2) 4 q11EdgeS000G033082P01AtanP4 q11EdgeS000G033082P01AtanP5 q11EdgeS000G033082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fed4f01260969600 : q11EdgeS000G033082P01AtanP6 = N3.frac (267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanP6_exact : (q11EdgeS000G033082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P01AtanP6 = N3.frac (267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fed4f01260969600
  have hBridge2 : q11EdgeS000G033082P01AtanP5 = N3.frac (1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2fafe2d88a466b7d
  have hBridge3 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15929947715 : Int) * (15929947715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (253763234202633721225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P01AtanDown ^ 2) = (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanDown) := pow_two q11EdgeS000G033082P01AtanDown
  have hBridge10 : (q11EdgeS000G033082P01AtanDown ^ 2) = N3.frac (253763234202633721225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1052309530463818914410346994919820144991825050751529310166971758242151676067291591052196152531728515625 : Int) * (253763234202633721225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P01AtanP5 * (q11EdgeS000G033082P01AtanDown ^ 2)) = N3.frac (267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P01AtanP5 * (q11EdgeS000G033082P01AtanDown ^ 2)) = q11EdgeS000G033082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P01AtanDown ^ 2) 5 q11EdgeS000G033082P01AtanP5 q11EdgeS000G033082P01AtanP6 q11EdgeS000G033082P01AtanP5_exact hBridge19
def q11EdgeS000G033082P01AtanSeries : QI := ⟨((9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Rat) / (819 * 2 ^ 507)), ((9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS000G033082P01AtanShifted : QI := ⟨((9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Rat) / (819 * 2 ^ 507)), ((9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS000G033082P01AtanPositive : QI := ⟨((50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611 : Rat) / (78105926513671875 * 2 ^ 507)), ((50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS000G033082P01AtanValue : QI := ⟨((847628921561 : Rat) / 549755813888), ((423814460781 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7c8cb9e8fdf67b87 : q11EdgeS000G033082P01AtanSeries.lo = N3.frac (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c773a9b7f400a01 : q11EdgeS000G033082P01AtanSeries.hi = N3.frac (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanSeries_exact : atser q11EdgeS000G033082P01AtanRatio = q11EdgeS000G033082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P01AtanRatio q11EdgeS000G033082P01AtanDown q11EdgeS000G033082P01AtanUp q11EdgeS000G033082P01AtanH0 q11EdgeS000G033082P01AtanP6 q11EdgeS000G033082P01AtanSeries
    q11EdgeS000G033082P01AtanDown_exact q11EdgeS000G033082P01AtanUp_exact q11EdgeS000G033082P01AtanH0_exact q11EdgeS000G033082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P01AtanDown = N3.frac (15929947715) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G033082P01AtanUp = N3.frac (31859895431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G033082P01AtanH0 = N3.frac (158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3e0ed7a85cc4e3d
  have hBridge7 : q11EdgeS000G033082P01AtanP6 = N3.frac (267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fed4f01260969600
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15929947715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15929947715 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (15929947715 : Int) * (158824447563555202717696595553714589141107841073568906130396922848109782885927869930017285135502145805870010518049463387 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (2530065145551193518809132672404174879050554665478482143106965953167277727952832777246496061254795872957815807639028015538716810705 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanH0) = N3.frac (2530065145551193518809132672404174879050554665478482143106965953167277727952832777246496061254795872957815807639028015538716810705) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15929947715 : Int) * (267037469832753603749554983344543518915573754928334765431716700336985277899444574538796827070866135331151385252539306640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4253892932381654702208238839196274086867203415234596385344036439060498357662897099943453694246794135589355777822773225767508544921875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanP6) = N3.frac (4253892932381654702208238839196274086867203415234596385344036439060498357662897099943453694246794135589355777822773225767508544921875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4253892932381654702208238839196274086867203415234596385344036439060498357662897099943453694246794135589355777822773225767508544921875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4253892932381654702208238839196274086867203415234596385344036439060498357662897099943453694246794135589355777822773225767508544921875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanP6) / (13 : Rat)) = N3.frac (4253892932381654702208238839196274086867203415234596385344036439060498357662897099943453694246794135589355777822773225767508544921875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((2530065145551193518809132672404174879050554665478482143106965953167277727952832777246496061254795872957815807639028015538716810705 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4253892932381654702208238839196274086867203415234596385344036439060498357662897099943453694246794135589355777822773225767508544921875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanH0) - ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanP6) / (13 : Rat))) = N3.frac (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((2530065145551193518809132672404174879050554665478482143106965953167277727952832777246496061254795872957815807639028015538716810705 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4253892932381654702208238839196274086867203415234596385344036439060498357662897099943453694246794135589355777822773225767508544921875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (9940648509232618721697639948968994159347159897237631168041335307639526774719748354908128020039497790016174851600161321195991189590654023932044556435923885 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanH0) + ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanP6) / (13 : Rat))) = N3.frac (9940648509232618721697639948968994159347159897237631168041335307639526774719748354908128020039497790016174851600161321195991189590654023932044556435923885) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31859895431 : Int) * 549755813888 - (15929947715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G033082P01AtanUp - q11EdgeS000G033082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((9940648509232618721697639948968994159347159897237631168041335307639526774719748354908128020039497790016174851600161321195991189590654023932044556435923885 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanH0) + ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P01AtanUp - q11EdgeS000G033082P01AtanDown)) = N3.frac (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P01AtanSeries.lo = N3.frac (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c8cb9e8fdf67b87
  have hBridge52 : q11EdgeS000G033082P01AtanSeries.hi = N3.frac (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c773a9b7f400a01
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanH0) - ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanP6) / (13 : Rat))) = q11EdgeS000G033082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanH0) + ((q11EdgeS000G033082P01AtanDown * q11EdgeS000G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P01AtanUp - q11EdgeS000G033082P01AtanDown)) = q11EdgeS000G033082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_813f1fc4c935beda : q11EdgeS000G033082P01AtanShifted.lo = N3.frac (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9711a6ab8cef85b9 : q11EdgeS000G033082P01AtanShifted.hi = N3.frac (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanShifted_exact : atanS q11EdgeS000G033082P01AtanReduced = q11EdgeS000G033082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P01AtanReduced q11EdgeS000G033082P01AtanRatio q11EdgeS000G033082P01AtanIndex q11EdgeS000G033082P01AtanSeries q11EdgeS000G033082P01AtanShifted
    q11EdgeS000G033082P01AtanIndex_exact q11EdgeS000G033082P01AtanRatio_exact q11EdgeS000G033082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P01AtanSeries.lo = N3.frac (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c8cb9e8fdf67b87
  have hBridge5 : q11EdgeS000G033082P01AtanSeries.hi = N3.frac (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c773a9b7f400a01
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P01AtanSeries.lo) = N3.frac (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P01AtanSeries.hi) = N3.frac (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P01AtanShifted.lo = N3.frac (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_813f1fc4c935beda
  have hBridge17 : q11EdgeS000G033082P01AtanShifted.hi = N3.frac (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9711a6ab8cef85b9
  have hInt18 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P01AtanSeries.lo) = q11EdgeS000G033082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P01AtanSeries.hi) = q11EdgeS000G033082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c8e0b2f2567299f9 : q11EdgeS000G033082P01AtanPositive.lo = N3.frac (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c1f1c042c259542 : q11EdgeS000G033082P01AtanPositive.hi = N3.frac (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P01AtanPositive_exact : atanP q11EdgeS000G033082P01AtanMagnitude = q11EdgeS000G033082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P01AtanMagnitude q11EdgeS000G033082P01AtanReduced q11EdgeS000G033082P01AtanShifted q11EdgeS000G033082P01AtanPositive
    q11EdgeS000G033082P01AtanReduced_exact q11EdgeS000G033082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P01AtanMagnitude = N3.frac (1269408196958251254743) (36782887412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36782887412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36782887412499999999 rfl
  have hInt7 : (1 : Int) * 36782887412500000000 < (1269408196958251254743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1232625309545751254742 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P01AtanShifted.lo = N3.frac (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_813f1fc4c935beda
  have hBridge24 : q11EdgeS000G033082P01AtanShifted.hi = N3.frac (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9711a6ab8cef85b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (9940648509544717362165022473078067417550358530588229541923490016203204698295575924987887302617443431911804725181691870095946270663819538102129652342399917 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611 : Int) * 100000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P01AtanShifted.hi) = N3.frac (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (9940648509232618721161649439488905666868921803498900633096067677319967630166399763586505226973972755423299686125065260111732361584984597485338479775767635 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077 : Int) * 200000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P01AtanShifted.lo) = N3.frac (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P01AtanPositive.lo = N3.frac (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8e0b2f2567299f9
  have hBridge46 : q11EdgeS000G033082P01AtanPositive.hi = N3.frac (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c1f1c042c259542
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P01AtanShifted.hi) = q11EdgeS000G033082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P01AtanShifted.lo) = q11EdgeS000G033082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P01AtanValue_exact : atanI q11EdgeS000G033082P01AtanArgument = q11EdgeS000G033082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P01AtanArgument q11EdgeS000G033082P01AtanMagnitude q11EdgeS000G033082P01AtanPositive q11EdgeS000G033082P01AtanValue
    q11EdgeS000G033082P01AtanMagnitude_exact q11EdgeS000G033082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P01AtanArgument = N3.frac (1269408196958251254743) (36782887412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36782887412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36782887412499999999 rfl
  have hInt7 : (0 : Int) * 36782887412500000000 ≤ (1269408196958251254743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269408196958251254743 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P01AtanPositive.lo = N3.frac (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8e0b2f2567299f9
  have hBridge10 : q11EdgeS000G033082P01AtanPositive.hi = N3.frac (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c1f1c042c259542
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1695257843122 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3979261410151320798956296033199435657575297967268970897411470066731984955187008627072837396886215938827173636741260846090883002278042756085598075864071431109205752283136 rfl
  have hInt13 : (50457732017524852085887429684116045027480392946157478626061473200104060951493283080126470758978924181067374970509371164477636772332533069134583381746110279895887716912611 : Int) * 1099511627776 < ((1695257843122 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28746652992521288961063264046168285358848406081916454671275244172412712057208358321772355542748983093235524047590669063046677216363072196437303097179128568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P01AtanPositive.lo) = N3.frac (1695257843122) 1099511627776 := root129_rdn_cert (1695257843122 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1695257843124 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3979261646266616322518642552331190537918762346543226316563423192059288542887918563706205078240125952604007348335021058526095780293062921582171876904011564562749170122751 rfl
  have hInt17 : (50457732017554616131862080396570268991529498613136170039984097543378861243335241904751738890842226878361240163938380843604035113838645818943560746263105096640008570434077 : Int) * 1099511627776 ≤ (1695257843124 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28746652756405993437500917527036530478504941702642199252123291047085408469507448385138987861395073079458690335996908850611464438348052030940729296139188435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS000G033082P01AtanPositive.hi) = N3.frac (1695257843124) 1099511627776 := root129_rup_cert (1695257843124 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P01AtanValue.lo = N3.frac (847628921561) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G033082P01AtanValue.hi = N3.frac (423814460781) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695257843122 : Int) * 549755813888 = (847628921561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P01AtanPositive.lo) = q11EdgeS000G033082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695257843124 : Int) * 274877906944 = (423814460781 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P01AtanPositive.hi) = q11EdgeS000G033082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P01 : EV := ⟨⟨((-551249375429 : Rat) / 1099511627776), ((-551249375425 : Rat) / 1099511627776)⟩, ⟨((778799271227 : Rat) / 1099511627776), ((194699817807 : Rat) / 274877906944)⟩, ⟨((847628921561 : Rat) / 549755813888), ((423814460781 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G033082P01AtU_exact : edge q11EdgeS000G033082P01U q11EdgeS000G033082Y = q11EdgeS000G033082P01 := by
  refine q11Edge082_exact q11EdgeS000G033082P01U q11EdgeS000G033082Y q11EdgeS000G033082P01LogArgument q11EdgeS000G033082P01AtanArgument q11EdgeS000G033082P01LogValue q11EdgeS000G033082P01AtanValue q11EdgeS000G033082P01
    q11EdgeS000G033082P01LogArgument_exact q11EdgeS000G033082P01AtanArgument_exact q11EdgeS000G033082P01LogValue_exact q11EdgeS000G033082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P01U = N3.frac (1269408196958251254743) (625412800917267222500) := rfl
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
  have hInt17 : 0 < (625412800917267222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625412800917267222499 rfl
  have hInt18 : (0 : Int) * 625412800917267222500 ≤ (1269408196958251254743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269408196958251254743 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P01LogValue.lo = N3.frac (778799271227) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G033082P01LogValue.hi = N3.frac (194699817807) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (778799271227 : Int) * (1099511627776 : Int) = (778799271227 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.lo) = N3.frac (778799271227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (194699817807 : Int) * (274877906944 : Int) = (194699817807 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.hi) = N3.frac (194699817807) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P01AtanValue.lo = N3.frac (847628921561) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G033082P01AtanValue.hi = N3.frac (423814460781) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((778799271227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320712356549 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.lo) - (1 : Rat)) = N3.frac (-320712356549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269408196958251254743 : Int) * (-320712356549 : Int) * (687648646768491909716545372160000 : Int) = (-407114894269097893678663643361907 : Int) * 625412800917267222500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.lo) - (1 : Rat))) = N3.frac (-407114894269097893678663643361907) (687648646768491909716545372160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (847628921561 : Int) * (2148902021151537217864204288 : Int) = (194863994933481604693203125 : Int) * 250165120366906889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P01AtanValue.lo) = N3.frac (194863994933481604693203125) (2148902021151537217864204288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148902021151537217864204288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687648646768491909716545372160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-407114894269097893678663643361907 : Int) * 2148902021151537217864204288 + (194863994933481604693203125 : Int) * 687648646768491909716545372160000) * (687648646768491909716545372160000 : Int) = (-344758415890383780176838643361907 : Int) * 687648646768491909716545372160000 * 2148902021151537217864204288 := rfl
  have hBridge57 : ((q11EdgeS000G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P01AtanValue.lo)) = N3.frac (-344758415890383780176838643361907) (687648646768491909716545372160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((194699817807 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80178089137 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.hi) - (1 : Rat)) = N3.frac (-80178089137) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269408196958251254743 : Int) * (-80178089137 : Int) * (171912161692122977429136343040000 : Int) = (-101778723566957121370426348026791 : Int) * 625412800917267222500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.hi) - (1 : Rat))) = N3.frac (-101778723566957121370426348026791) (171912161692122977429136343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074451010575768608932102144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (423814460781 : Int) * (1074451010575768608932102144 : Int) = (97431997466855748869765625 : Int) * 250165120366906889 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P01AtanValue.hi) = N3.frac (97431997466855748869765625) (1074451010575768608932102144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074451010575768608932102144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101778723566957121370426348026791 : Int) * 1074451010575768608932102144 + (97431997466855748869765625 : Int) * 171912161692122977429136343040000) * (171912161692122977429136343040000 : Int) = (-86189603972260201551263848026791 : Int) * 171912161692122977429136343040000 * 1074451010575768608932102144 := rfl
  have hBridge77 : ((q11EdgeS000G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P01AtanValue.hi)) = N3.frac (-86189603972260201551263848026791) (171912161692122977429136343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687648646768491909716545372160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-551249375429 : Int) * 687648646768491909716545372160000 ≤ (-344758415890383780176838643361907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617149859901074934190462015111168 rfl
  have hInt80 : (-344758415890383780176838643361907 : Int) * 1099511627776 < ((-551249375429 : Int)+1) * 687648646768491909716545372160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70498786867416975526083357048831 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P01AtanValue.lo))) = N3.frac (-551249375429) 1099511627776 := root129_rdn_cert (-551249375429 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171912161692122977429136343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-551249375425 : Int)-1) * 171912161692122977429136343040000 < (-86189603972260201551263848026791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7704854342950421399224067293183 rfl
  have hInt84 : (-86189603972260201551263848026791 : Int) * 1099511627776 ≤ (-551249375425 : Int) * 171912161692122977429136343040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164207307349172556029912275746816 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P01AtanValue.hi))) = N3.frac (-551249375425) 1099511627776 := root129_rup_cert (-551249375425 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P01.g.lo = N3.frac (-551249375429) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-551249375429 : Int) * 1099511627776 = (-551249375429 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P01AtanValue.lo))) = q11EdgeS000G033082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P01.g.hi = N3.frac (-551249375425) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-551249375425 : Int) * 1099511627776 = (-551249375425 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P01AtanValue.hi))) = q11EdgeS000G033082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P01.l.lo = N3.frac (778799271227) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778799271227 : Int) * 1099511627776 = (778799271227 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.lo) = q11EdgeS000G033082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P01.l.hi = N3.frac (194699817807) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (194699817807 : Int) * 274877906944 = (194699817807 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P01LogValue.hi) = q11EdgeS000G033082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P01.a.lo = N3.frac (847628921561) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (847628921561 : Int) * 549755813888 = (847628921561 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G033082P01AtanValue.lo = q11EdgeS000G033082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P01.a.hi = N3.frac (423814460781) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423814460781 : Int) * 274877906944 = (423814460781 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G033082P01AtanValue.hi = q11EdgeS000G033082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P01_exact : edge (q11EdgeS000G033082X - pinnedEdge 1) q11EdgeS000G033082Y = q11EdgeS000G033082P01 := by
  rw [q11EdgeS000G033082P01U_exact]
  exact q11EdgeS000G033082P01AtU_exact

end Li2Lean.P0.Q11Data
end
