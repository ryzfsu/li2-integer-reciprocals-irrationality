/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G016.Coordinates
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
def q11EdgeS001G016082F00U : Rat := ((227113884309980056581 : Rat) / 78271896254945845000)
def q11EdgeS001G016082F00LogArgument : Rat := ((51640899153442122959240539185959961409561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082F00AtanArgument : Rat := ((1312797019132832697 : Rat) / 44842493750000000)
theorem q11EdgeS001G016082F00U_exact : q11EdgeS001G016082X + frequencyEdge 0 = q11EdgeS001G016082F00U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 2 + (1 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (227113884309980056581 : Int) * 78271896254945845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G016082X + frequencyEdge 0) = N3.frac (227113884309980056581) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082F00U = N3.frac (227113884309980056581) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227113884309980056581 : Int) * 78271896254945845000 = (227113884309980056581 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X + frequencyEdge 0) = q11EdgeS001G016082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082F00LogArgument_exact : q11EdgeS001G016082F00U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082F00LogArgument := by
  have hBridge1 : q11EdgeS001G016082F00U = N3.frac (227113884309980056581) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227113884309980056581 : Int) * (227113884309980056581 : Int) * (6126489743345005395941623882764025000000 : Int) = (51580716446367005321388976685959961409561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082F00U * q11EdgeS001G016082F00U) = N3.frac (51580716446367005321388976685959961409561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00U ^ 2) = (q11EdgeS001G016082F00U * q11EdgeS001G016082F00U) := pow_two q11EdgeS001G016082F00U
  have hBridge8 : (q11EdgeS001G016082F00U ^ 2) = N3.frac (51580716446367005321388976685959961409561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt10 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551550283750000 : Int) * (1551550283750000 : Int) * (245059589733800215837664955310561 : Int) = (2407308283004705514062500000000 : Int) * 15654379250989169 * 15654379250989169 := rfl
  have hBridge14 : (q11EdgeS001G016082Y * q11EdgeS001G016082Y) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G016082Y ^ 2) = (q11EdgeS001G016082Y * q11EdgeS001G016082Y) := pow_two q11EdgeS001G016082Y
  have hBridge16 : (q11EdgeS001G016082Y ^ 2) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := hBridge15.trans hBridge14
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((51580716446367005321388976685959961409561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (51640899153442122959240539185959961409561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082F00U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (51640899153442122959240539185959961409561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082F00LogArgument = N3.frac (51640899153442122959240539185959961409561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51640899153442122959240539185959961409561 : Int) * 6126489743345005395941623882764025000000 = (51640899153442122959240539185959961409561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082F00U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082F00AtanArgument_exact : q11EdgeS001G016082F00U / q11EdgeS001G016082Y = q11EdgeS001G016082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G016082F00U = N3.frac (227113884309980056581) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44842493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227113884309980056581 : Int) * 15654379250989169 * (44842493750000000 : Int) = (1312797019132832697 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082F00U / q11EdgeS001G016082Y) = N3.frac (1312797019132832697) (44842493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082F00AtanArgument = N3.frac (1312797019132832697) (44842493750000000) := rfl
  have hInt10 : (44842493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (44842493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1312797019132832697 : Int) * 44842493750000000 = (1312797019132832697 : Int) * 44842493750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082F00U / q11EdgeS001G016082Y) = q11EdgeS001G016082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082F00LogK : Int := 3
def q11EdgeS001G016082F00LogDown : Rat := ((1158489026071 : Rat) / 1099511627776)
def q11EdgeS001G016082F00LogUp : Rat := ((144811128259 : Rat) / 137438953472)
def q11EdgeS001G016082F00LogY : Rat := ((58977398295 : Rat) / 2258000653847)
theorem q11EdgeS001G016082F00LogK_exact : logRed q11EdgeS001G016082F00LogArgument = q11EdgeS001G016082F00LogK := by
  have hBridge1 : q11EdgeS001G016082F00LogArgument = N3.frac (51640899153442122959240539185959961409561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3050128765820368652009661456801944528041 : Int) * 51640899153442122959240539185959961409561 + (-25709892385250744591956252134778788699570 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082F00LogArgument.num = (51640899153442122959240539185959961409561 : Int) ∧ q11EdgeS001G016082F00LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (3050128765820368652009661456801944528041) (-25709892385250744591956252134778788699570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51640899153442122959240539185959961409561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51640899153442122959240539185959961409561 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51640899153442122959240539185959961409561 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49011917946760043167532991062112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51640899153442122959240539185959961409561 : Int) * 1 * (49011917946760043167532991062112200000000 : Int) = (51640899153442122959240539185959961409561 : Int) * 6126489743345005395941623882764025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082F00LogArgument / pow2z (3 : Int)) = N3.frac (51640899153442122959240539185959961409561) (49011917946760043167532991062112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49011917946760043167532991062112200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49011917946760043167532991062112199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51640899153442122959240539185959961409561 : Int) * 3 ≤ (4 : Int) * 49011917946760043167532991062112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41124974326713803792410346690568915771317 rfl
  have hBridge42 : (q11EdgeS001G016082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49011917946760043167532991062112200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49011917946760043167532991062112199999999 rfl
  have hInt45 : (2 : Int) * 49011917946760043167532991062112200000000 ≤ (51640899153442122959240539185959961409561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56898861566806282542655635433655484228683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G016082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G016082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51640899153442122959240539185959961409561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G016082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G016082F00LogDown_exact : rdn (q11EdgeS001G016082F00LogArgument / pow2z q11EdgeS001G016082F00LogK) = q11EdgeS001G016082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogArgument = N3.frac (51640899153442122959240539185959961409561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49011917946760043167532991062112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51640899153442122959240539185959961409561 : Int) * 1 * (49011917946760043167532991062112200000000 : Int) = (51640899153442122959240539185959961409561 : Int) * 6126489743345005395941623882764025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F00LogArgument / pow2z q11EdgeS001G016082F00LogK) = N3.frac (51640899153442122959240539185959961409561) (49011917946760043167532991062112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49011917946760043167532991062112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158489026071 : Int) * 49011917946760043167532991062112200000000 ≤ (51640899153442122959240539185959961409561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3600569226494637774840688461392319566336 rfl
  have hInt18 : (51640899153442122959240539185959961409561 : Int) * 1099511627776 < ((1158489026071 : Int)+1) * 49011917946760043167532991062112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45411348720265405392692302600719880433663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082F00LogArgument / pow2z q11EdgeS001G016082F00LogK)) = N3.frac (1158489026071) 1099511627776 := root129_rdn_cert (1158489026071 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082F00LogDown = N3.frac (1158489026071) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158489026071 : Int) * 1099511627776 = (1158489026071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082F00LogArgument / pow2z q11EdgeS001G016082F00LogK)) = q11EdgeS001G016082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082F00LogUp_exact : rup (q11EdgeS001G016082F00LogArgument / pow2z q11EdgeS001G016082F00LogK) = q11EdgeS001G016082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogArgument = N3.frac (51640899153442122959240539185959961409561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49011917946760043167532991062112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51640899153442122959240539185959961409561 : Int) * 1 * (49011917946760043167532991062112200000000 : Int) = (51640899153442122959240539185959961409561 : Int) * 6126489743345005395941623882764025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F00LogArgument / pow2z q11EdgeS001G016082F00LogK) = N3.frac (51640899153442122959240539185959961409561) (49011917946760043167532991062112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49011917946760043167532991062112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158489026072 : Int)-1) * 49011917946760043167532991062112200000000 < (51640899153442122959240539185959961409561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3600569226494637774840688461392319566335 rfl
  have hInt18 : (51640899153442122959240539185959961409561 : Int) * 1099511627776 ≤ (1158489026072 : Int) * 49011917946760043167532991062112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45411348720265405392692302600719880433664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082F00LogArgument / pow2z q11EdgeS001G016082F00LogK)) = N3.frac (1158489026072) 1099511627776 := root129_rup_cert (1158489026072 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082F00LogUp = N3.frac (144811128259) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158489026072 : Int) * 137438953472 = (144811128259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082F00LogArgument / pow2z q11EdgeS001G016082F00LogK)) = q11EdgeS001G016082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082F00LogY_exact : logCoordinate q11EdgeS001G016082F00LogDown = q11EdgeS001G016082F00LogY := by
  have hBridge1 : q11EdgeS001G016082F00LogDown = N3.frac (1158489026071) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1158489026071 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (58977398295 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082F00LogDown - (1 : Rat)) = N3.frac (58977398295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1158489026071 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258000653847 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082F00LogDown + (1 : Rat)) = N3.frac (2258000653847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58977398295 : Int) * 1099511627776 * (2258000653847 : Int) = (58977398295 : Int) * 1099511627776 * (2258000653847 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082F00LogDown - (1 : Rat)) / (q11EdgeS001G016082F00LogDown + (1 : Rat))) = N3.frac (58977398295) (2258000653847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082F00LogDown = ((q11EdgeS001G016082F00LogDown - (1 : Rat)) / (q11EdgeS001G016082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082F00LogDown = N3.frac (58977398295) (2258000653847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt23 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58977398295 : Int) * 2258000653847 = (58977398295 : Int) * 2258000653847 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082F00LogDown = q11EdgeS001G016082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082F00LogH0 : Rat := ((265356755837725373692321406052631150104419733263379535452846400832122591537747498505975240551928884010139902183551027882534748 : Rat) / 265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773)
def q11EdgeS001G016082F00LogH1 : Rat := ((52054832371674556678177644431362276605776032582054729078357938346291753721102614455588134810845340717 : Rat) / 156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991)
def q11EdgeS001G016082F00LogH2 : Rat := ((10210495001479069237417334994071784692777847497428058153722590150201528653408 : Rat) / 51027596135833345314367659528430047672851405623865521943984417235863950847665)
def q11EdgeS001G016082F00LogH3 : Rat := ((286101048021990526244940714560103809731301316442391 : Rat) / 2001644642837366026517374366931361447701709904294637)
def q11EdgeS001G016082F00LogH4 : Rat := ((56115541482095098295056724 : Rat) / 504758128324574472074041491)
def q11EdgeS001G016082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082F00LogP1 : Rat := ((3478333509647068907025 : Rat) / 5098566952773479515899409)
def q11EdgeS001G016082F00LogP2 : Rat := ((12098804004333696005292824171888528094350625 : Rat) / 25995384971913844500225641128978720100022206549281)
def q11EdgeS001G016082F00LogP3 : Rat := ((42083675394926035916423369711848479435247103136740589995875640625 : Rat) / 132539210742424273543812102671246877072341313308741615438920564248997274929)
def q11EdgeS001G016082F00LogP4 : Rat := ((146381058335281077146022605590574204436930679316277335510572595272364103162040437890625 : Rat) / 675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961)
def q11EdgeS001G016082F00LogP5 : Rat := ((509162140385210558996797607682226543569427964083104305454534631693564471232064434348900067067864115244140625 : Rat) / 3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049)
def q11EdgeS001G016082F00LogP6 : Rat := ((1771035734745503045056750351376671518704862828497823461328404544620236189898321924369413689243016763020884081397947840254150390625 : Rat) / 17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041)
theorem q11EdgeS001G016082F00LogH6_exact : hsum (q11EdgeS001G016082F00LogY ^ 2) 6 0 = q11EdgeS001G016082F00LogH6 := by
  have hBridge1 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt2 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge6 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge8 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082F00LogH5_exact : hsum (q11EdgeS001G016082F00LogY ^ 2) 5 1 = q11EdgeS001G016082F00LogH5 := by
  have hBridge1 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt2 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge6 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge8 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3478333509647068907025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5098566952773479515899409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH6)) = q11EdgeS001G016082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 5 0 q11EdgeS001G016082F00LogH6 q11EdgeS001G016082F00LogH5 q11EdgeS001G016082F00LogH6_exact hBridge32
theorem q11EdgeS001G016082F00LogH4_exact : hsum (q11EdgeS001G016082F00LogY ^ 2) 4 2 = q11EdgeS001G016082F00LogH4 := by
  have hBridge1 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt2 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge6 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge8 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogH4 = N3.frac (56115541482095098295056724) (504758128324574472074041491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56084236480508274674893499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3478333509647068907025 : Int) * (1 : Int) * (56084236480508274674893499 : Int) = (3478333509647068907025 : Int) * 5098566952773479515899409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH5) = N3.frac (3478333509647068907025) (56084236480508274674893499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56084236480508274674893499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504758128324574472074041491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56084236480508274674893499 + (3478333509647068907025 : Int) * 9) * (504758128324574472074041491 : Int) = (56115541482095098295056724 : Int) * 9 * 56084236480508274674893499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH5)) = N3.frac (56115541482095098295056724) (504758128324574472074041491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504758128324574472074041491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504758128324574472074041491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56115541482095098295056724 : Int) * 504758128324574472074041491 = (56115541482095098295056724 : Int) * 504758128324574472074041491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH5)) = q11EdgeS001G016082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 4 1 q11EdgeS001G016082F00LogH5 q11EdgeS001G016082F00LogH4 q11EdgeS001G016082F00LogH5_exact hBridge32
theorem q11EdgeS001G016082F00LogH3_exact : hsum (q11EdgeS001G016082F00LogY ^ 2) 3 3 = q11EdgeS001G016082F00LogH3 := by
  have hBridge1 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt2 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge6 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge8 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogH3 = N3.frac (286101048021990526244940714560103809731301316442391) (2001644642837366026517374366931361447701709904294637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F00LogH4 = N3.frac (56115541482095098295056724) (504758128324574472074041491) := rfl
  have hInt19 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504758128324574472074041491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285949234691052289502482052418765921100244272042091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3478333509647068907025 : Int) * (56115541482095098295056724 : Int) * (285949234691052289502482052418765921100244272042091 : Int) = (21687618705462391779808877333984090151006342900 : Int) * 5098566952773479515899409 * 504758128324574472074041491 := rfl
  have hBridge23 : ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH4) = N3.frac (21687618705462391779808877333984090151006342900) (285949234691052289502482052418765921100244272042091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285949234691052289502482052418765921100244272042091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2001644642837366026517374366931361447701709904294637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285949234691052289502482052418765921100244272042091 + (21687618705462391779808877333984090151006342900 : Int) * 7) * (2001644642837366026517374366931361447701709904294637 : Int) = (286101048021990526244940714560103809731301316442391 : Int) * 7 * 285949234691052289502482052418765921100244272042091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH4)) = N3.frac (286101048021990526244940714560103809731301316442391) (2001644642837366026517374366931361447701709904294637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2001644642837366026517374366931361447701709904294637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2001644642837366026517374366931361447701709904294637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286101048021990526244940714560103809731301316442391 : Int) * 2001644642837366026517374366931361447701709904294637 = (286101048021990526244940714560103809731301316442391 : Int) * 2001644642837366026517374366931361447701709904294637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH4)) = q11EdgeS001G016082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 3 2 q11EdgeS001G016082F00LogH4 q11EdgeS001G016082F00LogH3 q11EdgeS001G016082F00LogH4_exact hBridge32
theorem q11EdgeS001G016082F00LogH2_exact : hsum (q11EdgeS001G016082F00LogY ^ 2) 2 4 = q11EdgeS001G016082F00LogH2 := by
  have hBridge1 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt2 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge6 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge8 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogH2 = N3.frac (10210495001479069237417334994071784692777847497428058153722590150201528653408) (51027596135833345314367659528430047672851405623865521943984417235863950847665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F00LogH3 = N3.frac (286101048021990526244940714560103809731301316442391) (2001644642837366026517374366931361447701709904294637) := rfl
  have hInt19 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2001644642837366026517374366931361447701709904294637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10205519227166669062873531905686009534570281124773104388796883447172790169533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3478333509647068907025 : Int) * (286101048021990526244940714560103809731301316442391 : Int) * (10205519227166669062873531905686009534570281124773104388796883447172790169533 : Int) = (995154862480034908760617677155031641513274530990752985141340605747696775 : Int) * 5098566952773479515899409 * 2001644642837366026517374366931361447701709904294637 := rfl
  have hBridge23 : ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH3) = N3.frac (995154862480034908760617677155031641513274530990752985141340605747696775) (10205519227166669062873531905686009534570281124773104388796883447172790169533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10205519227166669062873531905686009534570281124773104388796883447172790169533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51027596135833345314367659528430047672851405623865521943984417235863950847665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10205519227166669062873531905686009534570281124773104388796883447172790169533 + (995154862480034908760617677155031641513274530990752985141340605747696775 : Int) * 5) * (51027596135833345314367659528430047672851405623865521943984417235863950847665 : Int) = (10210495001479069237417334994071784692777847497428058153722590150201528653408 : Int) * 5 * 10205519227166669062873531905686009534570281124773104388796883447172790169533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH3)) = N3.frac (10210495001479069237417334994071784692777847497428058153722590150201528653408) (51027596135833345314367659528430047672851405623865521943984417235863950847665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51027596135833345314367659528430047672851405623865521943984417235863950847665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51027596135833345314367659528430047672851405623865521943984417235863950847665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10210495001479069237417334994071784692777847497428058153722590150201528653408 : Int) * 51027596135833345314367659528430047672851405623865521943984417235863950847665 = (10210495001479069237417334994071784692777847497428058153722590150201528653408 : Int) * 51027596135833345314367659528430047672851405623865521943984417235863950847665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH3)) = q11EdgeS001G016082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 2 3 q11EdgeS001G016082F00LogH3 q11EdgeS001G016082F00LogH2 q11EdgeS001G016082F00LogH3_exact hBridge32
theorem q11EdgeS001G016082F00LogH1_exact : hsum (q11EdgeS001G016082F00LogY ^ 2) 1 5 = q11EdgeS001G016082F00LogH1 := by
  have hBridge1 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt2 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge6 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge8 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogH1 = N3.frac (52054832371674556678177644431362276605776032582054729078357938346291753721102614455588134810845340717) (156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F00LogH2 = N3.frac (10210495001479069237417334994071784692777847497428058153722590150201528653408) (51027596135833345314367659528430047672851405623865521943984417235863950847665) := rfl
  have hInt19 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51027596135833345314367659528430047672851405623865521943984417235863950847665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52033523067526319551218785783351939721633997718963483462447426228193063679465585079281384650084505997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3478333509647068907025 : Int) * (10210495001479069237417334994071784692777847497428058153722590150201528653408 : Int) * (52033523067526319551218785783351939721633997718963483462447426228193063679465585079281384650084505997 : Int) = (7103101382745708986286216003445628047344954363748538636837372699563347212343125435583386920278240 : Int) * 5098566952773479515899409 * 51027596135833345314367659528430047672851405623865521943984417235863950847665 := rfl
  have hBridge23 : ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH2) = N3.frac (7103101382745708986286216003445628047344954363748538636837372699563347212343125435583386920278240) (52033523067526319551218785783351939721633997718963483462447426228193063679465585079281384650084505997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52033523067526319551218785783351939721633997718963483462447426228193063679465585079281384650084505997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52033523067526319551218785783351939721633997718963483462447426228193063679465585079281384650084505997 + (7103101382745708986286216003445628047344954363748538636837372699563347212343125435583386920278240 : Int) * 3) * (156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991 : Int) = (52054832371674556678177644431362276605776032582054729078357938346291753721102614455588134810845340717 : Int) * 3 * 52033523067526319551218785783351939721633997718963483462447426228193063679465585079281384650084505997 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH2)) = N3.frac (52054832371674556678177644431362276605776032582054729078357938346291753721102614455588134810845340717) (156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52054832371674556678177644431362276605776032582054729078357938346291753721102614455588134810845340717 : Int) * 156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991 = (52054832371674556678177644431362276605776032582054729078357938346291753721102614455588134810845340717 : Int) * 156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH2)) = q11EdgeS001G016082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 1 4 q11EdgeS001G016082F00LogH2 q11EdgeS001G016082F00LogH1 q11EdgeS001G016082F00LogH2_exact hBridge32
theorem q11EdgeS001G016082F00LogH0_exact : hsum (q11EdgeS001G016082F00LogY ^ 2) 0 6 = q11EdgeS001G016082F00LogH0 := by
  have hBridge1 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt2 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge6 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge8 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F00LogH0 = N3.frac (265356755837725373692321406052631150104419733263379535452846400832122591537747498505975240551928884010139902183551027882534748) (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F00LogH1 = N3.frac (52054832371674556678177644431362276605776032582054729078357938346291753721102614455588134810845340717) (156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991) := rfl
  have hInt19 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3478333509647068907025 : Int) * (52054832371674556678177644431362276605776032582054729078357938346291753721102614455588134810845340717 : Int) * (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 : Int) = (60354689259152205474844691213014826762462741011450660143326681939842736535318001776821449009673368342691745229020973278975 : Int) * 5098566952773479515899409 * 156100569202578958653656357350055819164901993156890450387342278684579191038396755237844153950253517991 := rfl
  have hBridge23 : ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH1) = N3.frac (60354689259152205474844691213014826762462741011450660143326681939842736535318001776821449009673368342691745229020973278975) (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 + (60354689259152205474844691213014826762462741011450660143326681939842736535318001776821449009673368342691745229020973278975 : Int) * 1) * (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 : Int) = (265356755837725373692321406052631150104419733263379535452846400832122591537747498505975240551928884010139902183551027882534748 : Int) * 1 * 265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH1)) = N3.frac (265356755837725373692321406052631150104419733263379535452846400832122591537747498505975240551928884010139902183551027882534748) (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265356755837725373692321406052631150104419733263379535452846400832122591537747498505975240551928884010139902183551027882534748 : Int) * 265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 = (265356755837725373692321406052631150104419733263379535452846400832122591537747498505975240551928884010139902183551027882534748 : Int) * 265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082F00LogY ^ 2) * q11EdgeS001G016082F00LogH1)) = q11EdgeS001G016082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 0 5 q11EdgeS001G016082F00LogH1 q11EdgeS001G016082F00LogH0 q11EdgeS001G016082F00LogH1_exact hBridge32
theorem q11EdgeS001G016082F00LogP0_exact : (q11EdgeS001G016082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082F00LogP0 := by
  have hBridge1 : q11EdgeS001G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082F00LogP1_exact : (q11EdgeS001G016082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082F00LogP1 := by
  have hBridge1 : q11EdgeS001G016082F00LogP1 = N3.frac (3478333509647068907025) (5098566952773479515899409) := rfl
  have hBridge2 : q11EdgeS001G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt4 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge8 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge10 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3478333509647068907025 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 1 * 5098566952773479515899409 := rfl
  have hBridge15 : (q11EdgeS001G016082F00LogP0 * (q11EdgeS001G016082F00LogY ^ 2)) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3478333509647068907025 : Int) * 5098566952773479515899409 = (3478333509647068907025 : Int) * 5098566952773479515899409 := rfl
  have hBridge19 : (q11EdgeS001G016082F00LogP0 * (q11EdgeS001G016082F00LogY ^ 2)) = q11EdgeS001G016082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 0 q11EdgeS001G016082F00LogP0 q11EdgeS001G016082F00LogP1 q11EdgeS001G016082F00LogP0_exact hBridge19
theorem q11EdgeS001G016082F00LogP2_exact : (q11EdgeS001G016082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082F00LogP2 := by
  have hBridge1 : q11EdgeS001G016082F00LogP2 = N3.frac (12098804004333696005292824171888528094350625) (25995384971913844500225641128978720100022206549281) := rfl
  have hBridge2 : q11EdgeS001G016082F00LogP1 = N3.frac (3478333509647068907025) (5098566952773479515899409) := rfl
  have hBridge3 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt4 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge8 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge10 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge9.trans hBridge8
  have hInt11 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25995384971913844500225641128978720100022206549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3478333509647068907025 : Int) * (3478333509647068907025 : Int) * (25995384971913844500225641128978720100022206549281 : Int) = (12098804004333696005292824171888528094350625 : Int) * 5098566952773479515899409 * 5098566952773479515899409 := rfl
  have hBridge15 : (q11EdgeS001G016082F00LogP1 * (q11EdgeS001G016082F00LogY ^ 2)) = N3.frac (12098804004333696005292824171888528094350625) (25995384971913844500225641128978720100022206549281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25995384971913844500225641128978720100022206549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25995384971913844500225641128978720100022206549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12098804004333696005292824171888528094350625 : Int) * 25995384971913844500225641128978720100022206549281 = (12098804004333696005292824171888528094350625 : Int) * 25995384971913844500225641128978720100022206549281 := rfl
  have hBridge19 : (q11EdgeS001G016082F00LogP1 * (q11EdgeS001G016082F00LogY ^ 2)) = q11EdgeS001G016082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 1 q11EdgeS001G016082F00LogP1 q11EdgeS001G016082F00LogP2 q11EdgeS001G016082F00LogP1_exact hBridge19
theorem q11EdgeS001G016082F00LogP3_exact : (q11EdgeS001G016082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082F00LogP3 := by
  have hBridge1 : q11EdgeS001G016082F00LogP3 = N3.frac (42083675394926035916423369711848479435247103136740589995875640625) (132539210742424273543812102671246877072341313308741615438920564248997274929) := rfl
  have hBridge2 : q11EdgeS001G016082F00LogP2 = N3.frac (12098804004333696005292824171888528094350625) (25995384971913844500225641128978720100022206549281) := rfl
  have hBridge3 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt4 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge8 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge10 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge9.trans hBridge8
  have hInt11 : (25995384971913844500225641128978720100022206549281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132539210742424273543812102671246877072341313308741615438920564248997274929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12098804004333696005292824171888528094350625 : Int) * (3478333509647068907025 : Int) * (132539210742424273543812102671246877072341313308741615438920564248997274929 : Int) = (42083675394926035916423369711848479435247103136740589995875640625 : Int) * 25995384971913844500225641128978720100022206549281 * 5098566952773479515899409 := rfl
  have hBridge15 : (q11EdgeS001G016082F00LogP2 * (q11EdgeS001G016082F00LogY ^ 2)) = N3.frac (42083675394926035916423369711848479435247103136740589995875640625) (132539210742424273543812102671246877072341313308741615438920564248997274929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132539210742424273543812102671246877072341313308741615438920564248997274929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132539210742424273543812102671246877072341313308741615438920564248997274929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42083675394926035916423369711848479435247103136740589995875640625 : Int) * 132539210742424273543812102671246877072341313308741615438920564248997274929 = (42083675394926035916423369711848479435247103136740589995875640625 : Int) * 132539210742424273543812102671246877072341313308741615438920564248997274929 := rfl
  have hBridge19 : (q11EdgeS001G016082F00LogP2 * (q11EdgeS001G016082F00LogY ^ 2)) = q11EdgeS001G016082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 2 q11EdgeS001G016082F00LogP2 q11EdgeS001G016082F00LogP3 q11EdgeS001G016082F00LogP2_exact hBridge19
theorem q11EdgeS001G016082F00LogP4_exact : (q11EdgeS001G016082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082F00LogP4 := by
  have hBridge1 : q11EdgeS001G016082F00LogP4 = N3.frac (146381058335281077146022605590574204436930679316277335510572595272364103162040437890625) (675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961) := rfl
  have hBridge2 : q11EdgeS001G016082F00LogP3 = N3.frac (42083675394926035916423369711848479435247103136740589995875640625) (132539210742424273543812102671246877072341313308741615438920564248997274929) := rfl
  have hBridge3 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt4 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge8 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge10 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge9.trans hBridge8
  have hInt11 : (132539210742424273543812102671246877072341313308741615438920564248997274929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42083675394926035916423369711848479435247103136740589995875640625 : Int) * (3478333509647068907025 : Int) * (675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961 : Int) = (146381058335281077146022605590574204436930679316277335510572595272364103162040437890625 : Int) * 132539210742424273543812102671246877072341313308741615438920564248997274929 * 5098566952773479515899409 := rfl
  have hBridge15 : (q11EdgeS001G016082F00LogP3 * (q11EdgeS001G016082F00LogY ^ 2)) = N3.frac (146381058335281077146022605590574204436930679316277335510572595272364103162040437890625) (675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146381058335281077146022605590574204436930679316277335510572595272364103162040437890625 : Int) * 675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961 = (146381058335281077146022605590574204436930679316277335510572595272364103162040437890625 : Int) * 675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961 := rfl
  have hBridge19 : (q11EdgeS001G016082F00LogP3 * (q11EdgeS001G016082F00LogY ^ 2)) = q11EdgeS001G016082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 3 q11EdgeS001G016082F00LogP3 q11EdgeS001G016082F00LogP4 q11EdgeS001G016082F00LogP3_exact hBridge19
theorem q11EdgeS001G016082F00LogP5_exact : (q11EdgeS001G016082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082F00LogP5 := by
  have hBridge1 : q11EdgeS001G016082F00LogP5 = N3.frac (509162140385210558996797607682226543569427964083104305454534631693564471232064434348900067067864115244140625) (3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049) := rfl
  have hBridge2 : q11EdgeS001G016082F00LogP4 = N3.frac (146381058335281077146022605590574204436930679316277335510572595272364103162040437890625) (675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961) := rfl
  have hBridge3 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt4 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge8 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge10 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge9.trans hBridge8
  have hInt11 : (675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146381058335281077146022605590574204436930679316277335510572595272364103162040437890625 : Int) * (3478333509647068907025 : Int) * (3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049 : Int) = (509162140385210558996797607682226543569427964083104305454534631693564471232064434348900067067864115244140625 : Int) * 675760039838004150015828386796778437943298671674850434577239301664844982850202403627030969481616961 * 5098566952773479515899409 := rfl
  have hBridge15 : (q11EdgeS001G016082F00LogP4 * (q11EdgeS001G016082F00LogY ^ 2)) = N3.frac (509162140385210558996797607682226543569427964083104305454534631693564471232064434348900067067864115244140625) (3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (509162140385210558996797607682226543569427964083104305454534631693564471232064434348900067067864115244140625 : Int) * 3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049 = (509162140385210558996797607682226543569427964083104305454534631693564471232064434348900067067864115244140625 : Int) * 3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049 := rfl
  have hBridge19 : (q11EdgeS001G016082F00LogP4 * (q11EdgeS001G016082F00LogY ^ 2)) = q11EdgeS001G016082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 4 q11EdgeS001G016082F00LogP4 q11EdgeS001G016082F00LogP5 q11EdgeS001G016082F00LogP4_exact hBridge19
theorem q11EdgeS001G016082F00LogP6_exact : (q11EdgeS001G016082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082F00LogP6 := by
  have hBridge1 : q11EdgeS001G016082F00LogP6 = N3.frac (1771035734745503045056750351376671518704862828497823461328404544620236189898321924369413689243016763020884081397947840254150390625) (17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041) := rfl
  have hBridge2 : q11EdgeS001G016082F00LogP5 = N3.frac (509162140385210558996797607682226543569427964083104305454534631693564471232064434348900067067864115244140625) (3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049) := rfl
  have hBridge3 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hInt4 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge8 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge10 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge9.trans hBridge8
  have hInt11 : (3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (509162140385210558996797607682226543569427964083104305454534631693564471232064434348900067067864115244140625 : Int) * (3478333509647068907025 : Int) * (17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041 : Int) = (1771035734745503045056750351376671518704862828497823461328404544620236189898321924369413689243016763020884081397947840254150390625 : Int) * 3445407807122937941387617680018417341268276240550234867437702261690685049366391954599979468869080657685678057640545544276049 * 5098566952773479515899409 := rfl
  have hBridge15 : (q11EdgeS001G016082F00LogP5 * (q11EdgeS001G016082F00LogY ^ 2)) = N3.frac (1771035734745503045056750351376671518704862828497823461328404544620236189898321924369413689243016763020884081397947840254150390625) (17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1771035734745503045056750351376671518704862828497823461328404544620236189898321924369413689243016763020884081397947840254150390625 : Int) * 17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041 = (1771035734745503045056750351376671518704862828497823461328404544620236189898321924369413689243016763020884081397947840254150390625 : Int) * 17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041 := rfl
  have hBridge19 : (q11EdgeS001G016082F00LogP5 * (q11EdgeS001G016082F00LogY ^ 2)) = q11EdgeS001G016082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00LogY ^ 2) 5 q11EdgeS001G016082F00LogP5 q11EdgeS001G016082F00LogP6 q11EdgeS001G016082F00LogP5_exact hBridge19
def q11EdgeS001G016082F00LogPositive : QI := ⟨((2343820171099 : Rat) / 1099511627776), ((2343820171101 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082F00LogPositive_exact : logPos q11EdgeS001G016082F00LogArgument q11EdgeS001G016082F00LogK = q11EdgeS001G016082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082F00LogArgument q11EdgeS001G016082F00LogK q11EdgeS001G016082F00LogDown q11EdgeS001G016082F00LogUp q11EdgeS001G016082F00LogY q11EdgeS001G016082F00LogH0 q11EdgeS001G016082F00LogP6 q11EdgeS001G016082F00LogPositive
    q11EdgeS001G016082F00LogDown_exact q11EdgeS001G016082F00LogUp_exact q11EdgeS001G016082F00LogY_exact q11EdgeS001G016082F00LogH0_exact q11EdgeS001G016082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F00LogDown = N3.frac (1158489026071) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082F00LogUp = N3.frac (144811128259) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G016082F00LogY = N3.frac (58977398295) (2258000653847) := rfl
  have hBridge7 : q11EdgeS001G016082F00LogH0 = N3.frac (265356755837725373692321406052631150104419733263379535452846400832122591537747498505975240551928884010139902183551027882534748) (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773) := rfl
  have hBridge8 : q11EdgeS001G016082F00LogP6 = N3.frac (1771035734745503045056750351376671518704862828497823461328404544620236189898321924369413689243016763020884081397947840254150390625) (17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1158489026071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158489026070 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258000653847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258000653846 rfl
  have hInt15 : (0 : Int) * 2258000653847 ≤ (58977398295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58977398295 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G016082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58977398295 : Int) * (265356755837725373692321406052631150104419733263379535452846400832122591537747498505975240551928884010139902183551027882534748 : Int) * (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 : Int) = (15650051079310595751079754347920451072432293448531995000154595373333313511389330746526819199439545422780877829751629168884902306973454660 : Int) * 2258000653847 * 265296401148466221486846561361418135277657270522368084792703074150182748801212180504198419102919210641797210438322006909255773 := rfl
  have hBridge21 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0) = N3.frac (15650051079310595751079754347920451072432293448531995000154595373333313511389330746526819199439545422780877829751629168884902306973454660) (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15650051079310595751079754347920451072432293448531995000154595373333313511389330746526819199439545422780877829751629168884902306973454660 : Int) * (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 : Int) = (31300102158621191502159508695840902144864586897063990000309190746666627022778661493053638398879090845561755659503258337769804613946909320 : Int) * 1 * 599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) = N3.frac (31300102158621191502159508695840902144864586897063990000309190746666627022778661493053638398879090845561755659503258337769804613946909320) (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39665489989475917421446838189930715675439954694602894613298385555132465934273100309987316321669738397837308668020522867538953735181378977188238681349990767692727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58977398295 : Int) * (1771035734745503045056750351376671518704862828497823461328404544620236189898321924369413689243016763020884081397947840254150390625 : Int) * (39665489989475917421446838189930715675439954694602894613298385555132465934273100309987316321669738397837308668020522867538953735181378977188238681349990767692727 : Int) = (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375 : Int) * 2258000653847 * 17566642384224753951835314900029040848605705472235690304875547733910631868914165064688764955763878815984249988116306859015085424599122834068011955041 := rfl
  have hBridge31 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) = N3.frac (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375) (39665489989475917421446838189930715675439954694602894613298385555132465934273100309987316321669738397837308668020522867538953735181378977188238681349990767692727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258000653847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (58977398295 : Int) * (58977398295 : Int) * (5098566952773479515899409 : Int) = (3478333509647068907025 : Int) * 2258000653847 * 2258000653847 := rfl
  have hBridge36 : (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) = N3.frac (3478333509647068907025) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G016082F00LogY ^ 2) = (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogY) := pow_two q11EdgeS001G016082F00LogY
  have hBridge38 : (q11EdgeS001G016082F00LogY ^ 2) = N3.frac (3478333509647068907025) (5098566952773479515899409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5098566952773479515899409 - (3478333509647068907025 : Int) * 1) * (5098566952773479515899409 : Int) = (5095088619263832446992384 : Int) * 1 * 5098566952773479515899409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2)) = N3.frac (5095088619263832446992384) (5098566952773479515899409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39665489989475917421446838189930715675439954694602894613298385555132465934273100309987316321669738397837308668020522867538953735181378977188238681349990767692727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5098566952773479515899409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39638429483203284738584328664729371078345874653104942642635457525317205054944952817600046148629895099185069862343399348448483446633993561733359834448716892209152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5095088619263832446992384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375 : Int) * 5098566952773479515899409 * (39638429483203284738584328664729371078345874653104942642635457525317205054944952817600046148629895099185069862343399348448483446633993561733359834448716892209152 : Int) = (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375 : Int) * 39665489989475917421446838189930715675439954694602894613298385555132465934273100309987316321669738397837308668020522867538953735181378977188238681349990767692727 * (5095088619263832446992384 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))) = N3.frac (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375) (39638429483203284738584328664729371078345874653104942642635457525317205054944952817600046148629895099185069862343399348448483446633993561733359834448716892209152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39638429483203284738584328664729371078345874653104942642635457525317205054944952817600046148629895099185069862343399348448483446633993561733359834448716892209152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375 : Int) * (19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576 : Int) = (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375 : Int) * 1 * 39638429483203284738584328664729371078345874653104942642635457525317205054944952817600046148629895099185069862343399348448483446633993561733359834448716892209152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2)))) = N3.frac (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375) (19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G016082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G016082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G016082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G016082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((144811128259 : Int) * 1099511627776 - (1158489026071 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G016082F00LogUp - q11EdgeS001G016082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158489026071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1158489026071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1158489026071 : Int) = (1 : Int) * 1099511627776 * (1158489026071 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G016082F00LogUp - q11EdgeS001G016082F00LogDown) / q11EdgeS001G016082F00LogDown) = N3.frac (1) (1158489026071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((31300102158621191502159508695840902144864586897063990000309190746666627022778661493053638398879090845561755659503258337769804613946909320 : Int) * 19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576 - (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375 : Int) * 599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731) * (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) = (79738397145093074041203794946367611787796199737286170904420181284595610734068150180498679030958178127897297107943414075422005519383723099419626086687967847512565 : Int) * 599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 * 19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) = N3.frac (79738397145093074041203794946367611787796199737286170904420181284595610734068150180498679030958178127897297107943414075422005519383723099419626086687967847512565) (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G016082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((79738397145093074041203794946367611787796199737286170904420181284595610734068150180498679030958178127897297107943414075422005519383723099419626086687967847512565 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352) * (727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 : Int) = (1551214017079544803927410151567437752535225468419807130196781391203509630656473407771658181036159452803768625294596046955391348822747373990847991856049280176608623495809828404601 : Int) * 1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) + ((q11EdgeS001G016082F00LogK : Rat) * L2.lo)) = N3.frac (1551214017079544803927410151567437752535225468419807130196781391203509630656473407771658181036159452803768625294596046955391348822747373990847991856049280176608623495809828404601) (727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((31300102158621191502159508695840902144864586897063990000309190746666627022778661493053638398879090845561755659503258337769804613946909320 : Int) * 19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576 + (104451079922763503548447296351523157730039237589656410819360844624955769288606587685665777866110756680044307871631970170304061614720458984375 : Int) * 599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731) * (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) = (79738397145093074057289261254473191334257083375420737194846223873402698000249720252741867501403592631489826899324470604148828931615046505646451575354918531106315 : Int) * 599039447256492729838493056064245755936113613729880494700728678885639570667676859004660616463015312815595221676911745066628787030159408731 * 19819214741601642369292164332364685539172937326552471321317728762658602527472476408800023074314947549592534931171699674224241723316996780866679917224358446104576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) = N3.frac (79738397145093074057289261254473191334257083375420737194846223873402698000249720252741867501403592631489826899324470604148828931615046505646451575354918531106315) (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158489026071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((79738397145093074057289261254473191334257083375420737194846223873402698000249720252741867501403592631489826899324470604148828931615046505646451575354918531106315 : Int) * 1158489026071 + (1 : Int) * 1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352) * (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) = (79738397146410375732799304492012053945569226733706768983037053084399398663639471384933177834188755106645206079914648475957446517964850016054993591952085564130827 : Int) * 1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 * 1158489026071 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) + ((q11EdgeS001G016082F00LogUp - q11EdgeS001G016082F00LogDown) / q11EdgeS001G016082F00LogDown)) = N3.frac (79738397146410375732799304492012053945569226733706768983037053084399398663639471384933177834188755106645206079914648475957446517964850016054993591952085564130827) (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G016082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((79738397146410375732799304492012053945569226733706768983037053084399398663639471384933177834188755106645206079914648475957446517964850016054993591952085564130827 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352) * (727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 : Int) = (1551214017080172942324709798016981906485477771046033956119826463912706393125190847684744421798429769418482634723639810728590104357721371841924674587367918011633678933316898374279 : Int) * 1526079535103326462435496653592080786516316174144540291741465114724712394615380683477601776722250961318625189700220874915266612695408752126734353626275600350052352 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) + ((q11EdgeS001G016082F00LogUp - q11EdgeS001G016082F00LogDown) / q11EdgeS001G016082F00LogDown)) + ((q11EdgeS001G016082F00LogK : Rat) * L2.hi)) = N3.frac (1551214017080172942324709798016981906485477771046033956119826463912706393125190847684744421798429769418482634723639810728590104357721371841924674587367918011633678933316898374279) (727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343820171099 : Int) * 727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 ≤ (1551214017079544803927410151567437752535225468419807130196781391203509630656473407771658181036159452803768625294596046955391348822747373990847991856049280176608623495809828404601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285640199755528500789360110895048622691817905474092517099600910544270183674947413532808874772252598884885226222324735895371696960503101457613730959709952532583944482086637797376 rfl
  have hInt114 : (1551214017079544803927410151567437752535225468419807130196781391203509630656473407771658181036159452803768625294596046955391348822747373990847991856049280176608623495809828404601 : Int) * 1099511627776 < ((2343820171099 : Int)+1) * 727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 442051228955087831472439059404519928617918429395549879703999932277190728369282419820997514427123965769763168219385199729354890666625858258579636820153214443416055517913362202623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) + ((q11EdgeS001G016082F00LogK : Rat) * L2.lo))) = N3.frac (2343820171099) 1099511627776 := root129_rdn_cert (2343820171099 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343820171101 : Int)-1) * 727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 < (1551214017080172942324709798016981906485477771046033956119826463912706393125190847684744421798429769418482634723639810728590104357721371841924674587367918011633678933316898374279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248594242728454239095152703622129857836898650249531725401206655171545909467642124571481351943974374269557909191998180907395184405023605851885504095266035394622290351071380373503 rfl
  have hInt118 : (1551214017080172942324709798016981906485477771046033956119826463912706393125190847684744421798429769418482634723639810728590104357721371841924674587367918011633678933316898374279 : Int) * 1099511627776 ≤ (2343820171101 : Int) * 727691428710616332261799170299568551309736334869642396803600842821460912044229833353806389199376564654648394441709935624726587627128959716193367779863166976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479097185982162093166646466677438693472837684620110671402394187649915002576587708782325037255402190385090485249711754717331403222105353864307863684597131581377709648928619626496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) + ((q11EdgeS001G016082F00LogUp - q11EdgeS001G016082F00LogDown) / q11EdgeS001G016082F00LogDown)) + ((q11EdgeS001G016082F00LogK : Rat) * L2.hi))) = N3.frac (2343820171101) 1099511627776 := root129_rup_cert (2343820171101 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G016082F00LogPositive.lo = N3.frac (2343820171099) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G016082F00LogPositive.hi = N3.frac (2343820171101) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343820171099 : Int) * 1099511627776 = (2343820171099 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) + ((q11EdgeS001G016082F00LogK : Rat) * L2.lo))) = q11EdgeS001G016082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343820171101 : Int) * 1099511627776 = (2343820171101 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F00LogY * q11EdgeS001G016082F00LogP6) / ((1 : Rat) - (q11EdgeS001G016082F00LogY ^ 2))))) + ((q11EdgeS001G016082F00LogUp - q11EdgeS001G016082F00LogDown) / q11EdgeS001G016082F00LogDown)) + ((q11EdgeS001G016082F00LogK : Rat) * L2.hi))) = q11EdgeS001G016082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G016082F00LogValue : QI := ⟨((2343820171099 : Rat) / 1099511627776), ((2343820171101 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082F00LogValue_exact : logI q11EdgeS001G016082F00LogArgument = q11EdgeS001G016082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082F00LogArgument q11EdgeS001G016082F00LogK q11EdgeS001G016082F00LogPositive q11EdgeS001G016082F00LogValue q11EdgeS001G016082F00LogK_exact q11EdgeS001G016082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F00LogArgument = N3.frac (51640899153442122959240539185959961409561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (51640899153442122959240539185959961409561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51640899153442122959240539185959961409560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082F00LogPositive.lo = N3.frac (2343820171099) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082F00LogPositive.hi = N3.frac (2343820171101) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082F00LogValue.lo = N3.frac (2343820171099) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082F00LogValue.hi = N3.frac (2343820171101) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343820171099 : Int) * 1099511627776 = (2343820171099 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082F00LogPositive.lo = q11EdgeS001G016082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343820171101 : Int) * 1099511627776 = (2343820171101 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082F00LogPositive.hi = q11EdgeS001G016082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082F00AtanMagnitude : Rat := ((1312797019132832697 : Rat) / 44842493750000000)
def q11EdgeS001G016082F00AtanReduced : Rat := ((44842493750000000 : Rat) / 1312797019132832697)
def q11EdgeS001G016082F00AtanRatio : Rat := ((44842493750000000 : Rat) / 1312797019132832697)
def q11EdgeS001G016082F00AtanDown : Rat := ((18778547855 : Rat) / 549755813888)
def q11EdgeS001G016082F00AtanUp : Rat := ((37557095711 : Rat) / 1099511627776)
def q11EdgeS001G016082F00AtanIndex : Nat := 0
theorem q11EdgeS001G016082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082F00AtanArgument = q11EdgeS001G016082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082F00AtanArgument = N3.frac (1312797019132832697) (44842493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44842493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44842493749999999 rfl
  have hInt5 : (0 : Int) * 44842493750000000 ≤ (1312797019132832697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1312797019132832697 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082F00AtanMagnitude = N3.frac (1312797019132832697) (44842493750000000) := rfl
  have hInt8 : (44842493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44842493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1312797019132832697 : Int) * 44842493750000000 = (1312797019132832697 : Int) * 44842493750000000 := rfl
  have hBridge11 : q11EdgeS001G016082F00AtanArgument = q11EdgeS001G016082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082F00AtanMagnitude = q11EdgeS001G016082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G016082F00AtanMagnitude = N3.frac (1312797019132832697) (44842493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44842493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44842493749999999 rfl
  have hInt5 : (1 : Int) * 44842493750000000 < (1312797019132832697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267954525382832696 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (44842493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 44842493750000000 * (1312797019132832697 : Int) = (44842493750000000 : Int) * 1 * (1312797019132832697 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082F00AtanMagnitude) = N3.frac (44842493750000000) (1312797019132832697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082F00AtanReduced = N3.frac (44842493750000000) (1312797019132832697) := rfl
  have hInt14 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (44842493750000000 : Int) * 1312797019132832697 = (44842493750000000 : Int) * 1312797019132832697 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082F00AtanMagnitude) = q11EdgeS001G016082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082F00AtanIndex_exact : atIdx q11EdgeS001G016082F00AtanReduced = q11EdgeS001G016082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G016082F00AtanReduced = N3.frac (44842493750000000) (1312797019132832697) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1312797019132832697 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1312797019132832696 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (44842493750000000 : Int) * 8 < (1 : Int) * 1312797019132832697 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954057069132832696 rfl
  have hBridge13 : q11EdgeS001G016082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082F00AtanIndex]
theorem q11EdgeS001G016082F00AtanRatio_exact : (q11EdgeS001G016082F00AtanReduced - (q11EdgeS001G016082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082F00AtanReduced * ((q11EdgeS001G016082F00AtanIndex : Rat) / 4)) = q11EdgeS001G016082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G016082F00AtanReduced = N3.frac (44842493750000000) (1312797019132832697) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((44842493750000000 : Int) * 1 - (0 : Int) * 1312797019132832697) * (1312797019132832697 : Int) = (44842493750000000 : Int) * 1312797019132832697 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082F00AtanReduced - ((q11EdgeS001G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (44842493750000000) (1312797019132832697) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44842493750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1312797019132832697 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082F00AtanReduced * ((q11EdgeS001G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082F00AtanReduced * ((q11EdgeS001G016082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (44842493750000000 : Int) * 1 * (1312797019132832697 : Int) = (44842493750000000 : Int) * 1312797019132832697 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082F00AtanReduced - ((q11EdgeS001G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082F00AtanReduced * ((q11EdgeS001G016082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (44842493750000000) (1312797019132832697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082F00AtanRatio = N3.frac (44842493750000000) (1312797019132832697) := rfl
  have hInt35 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1312797019132832697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (44842493750000000 : Int) * 1312797019132832697 = (44842493750000000 : Int) * 1312797019132832697 := rfl
  have hBridge38 : ((q11EdgeS001G016082F00AtanReduced - ((q11EdgeS001G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082F00AtanReduced * ((q11EdgeS001G016082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082F00AtanDown_exact : rdn q11EdgeS001G016082F00AtanRatio = q11EdgeS001G016082F00AtanDown := by
  have hBridge1 : q11EdgeS001G016082F00AtanRatio = N3.frac (44842493750000000) (1312797019132832697) := rfl
  have hInt2 : 0 < (1312797019132832697 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37557095710 : Int) * 1312797019132832697 ≤ (44842493750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223107595353570130 rfl
  have hInt4 : (44842493750000000 : Int) * 1099511627776 < ((37557095710 : Int)+1) * 1312797019132832697 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89689423779262566 rfl
  have hBridge5 : (rdn q11EdgeS001G016082F00AtanRatio) = N3.frac (37557095710) 1099511627776 := root129_rdn_cert (37557095710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37557095710 : Int) * 549755813888 = (18778547855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082F00AtanRatio) = q11EdgeS001G016082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082F00AtanUp_exact : rup q11EdgeS001G016082F00AtanRatio = q11EdgeS001G016082F00AtanUp := by
  have hBridge1 : q11EdgeS001G016082F00AtanRatio = N3.frac (44842493750000000) (1312797019132832697) := rfl
  have hInt2 : 0 < (1312797019132832697 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37557095711 : Int)-1) * 1312797019132832697 < (44842493750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223107595353570129 rfl
  have hInt4 : (44842493750000000 : Int) * 1099511627776 ≤ (37557095711 : Int) * 1312797019132832697 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89689423779262567 rfl
  have hBridge5 : (rup q11EdgeS001G016082F00AtanRatio) = N3.frac (37557095711) 1099511627776 := root129_rup_cert (37557095711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082F00AtanUp = N3.frac (37557095711) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37557095711 : Int) * 1099511627776 = (37557095711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082F00AtanRatio) = q11EdgeS001G016082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082F00AtanH0 : Rat := ((1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G016082F00AtanH1 : Rat := ((1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G016082F00AtanH2 : Rat := ((19115710915899404949773255625229823738233833378208185218764754004787473637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G016082F00AtanH3 : Rat := ((9034842782655039389659424728746281425067803763839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G016082F00AtanH4 : Rat := ((3321372299204347504532759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G016082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082F00AtanP1 : Rat := ((352633859542525101025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G016082F00AtanP2 : Rat := ((124350638895857321251954696192186456050625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G016082F00AtanP3 : Rat := ((43850245730425009235977783477625916675054932996377050639390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G016082F00AtanP4 : Rat := ((15463081393807903711863390477917072201391646330791282007290798859298814672562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G016082F00AtanP5 : Rat := ((5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G016082F00AtanP6 : Rat := ((1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G016082F00AtanH6_exact : hsum (-q11EdgeS001G016082F00AtanDown ^ 2) 6 0 = q11EdgeS001G016082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge8 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (-352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082F00AtanH5_exact : hsum (-q11EdgeS001G016082F00AtanDown ^ 2) 5 1 = q11EdgeS001G016082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge8 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (-352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-352633859542525101025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH6)) = q11EdgeS001G016082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F00AtanDown ^ 2) 5 0 q11EdgeS001G016082F00AtanH6 q11EdgeS001G016082F00AtanH5 q11EdgeS001G016082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5824584e1b850d9e : q11EdgeS001G016082F00AtanH4 = N3.frac (3321372299204347504532759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanH4_exact : hsum (-q11EdgeS001G016082F00AtanDown ^ 2) 4 2 = q11EdgeS001G016082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge8 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (-352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F00AtanH4 = N3.frac (3321372299204347504532759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5824584e1b850d9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-352633859542525101025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-352633859542525101025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH5) = N3.frac (-352633859542525101025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-352633859542525101025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321372299204347504532759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH5)) = N3.frac (3321372299204347504532759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321372299204347504532759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321372299204347504532759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH5)) = q11EdgeS001G016082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F00AtanDown ^ 2) 4 1 q11EdgeS001G016082F00AtanH5 q11EdgeS001G016082F00AtanH4 q11EdgeS001G016082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c3c7ad9a2ab208b : q11EdgeS001G016082F00AtanH3 = N3.frac (9034842782655039389659424728746281425067803763839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanH3_exact : hsum (-q11EdgeS001G016082F00AtanDown ^ 2) 3 3 = q11EdgeS001G016082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge8 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (-352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F00AtanH3 = N3.frac (9034842782655039389659424728746281425067803763839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c3c7ad9a2ab208b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F00AtanH4 = N3.frac (3321372299204347504532759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5824584e1b850d9e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-352633859542525101025 : Int) * (3321372299204347504532759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1171228332846059532267881955102822721896977975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH4) = N3.frac (-1171228332846059532267881955102822721896977975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1171228332846059532267881955102822721896977975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9034842782655039389659424728746281425067803763839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH4)) = N3.frac (9034842782655039389659424728746281425067803763839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9034842782655039389659424728746281425067803763839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9034842782655039389659424728746281425067803763839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH4)) = q11EdgeS001G016082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F00AtanDown ^ 2) 3 2 q11EdgeS001G016082F00AtanH4 q11EdgeS001G016082F00AtanH3 q11EdgeS001G016082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f99dc3faffb64c1f : q11EdgeS001G016082F00AtanH2 = N3.frac (19115710915899404949773255625229823738233833378208185218764754004787473637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanH2_exact : hsum (-q11EdgeS001G016082F00AtanDown ^ 2) 2 4 = q11EdgeS001G016082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge8 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (-352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F00AtanH2 = N3.frac (19115710915899404949773255625229823738233833378208185218764754004787473637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f99dc3faffb64c1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F00AtanH3 = N3.frac (9034842782655039389659424728746281425067803763839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c3c7ad9a2ab208b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-352633859542525101025 : Int) * (9034842782655039389659424728746281425067803763839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3185991480807573799177525000418163192128138529625262429152628716834975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH3) = N3.frac (-3185991480807573799177525000418163192128138529625262429152628716834975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3185991480807573799177525000418163192128138529625262429152628716834975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19115710915899404949773255625229823738233833378208185218764754004787473637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH3)) = N3.frac (19115710915899404949773255625229823738233833378208185218764754004787473637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19115710915899404949773255625229823738233833378208185218764754004787473637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19115710915899404949773255625229823738233833378208185218764754004787473637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH3)) = q11EdgeS001G016082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F00AtanDown ^ 2) 2 3 q11EdgeS001G016082F00AtanH3 q11EdgeS001G016082F00AtanH2 q11EdgeS001G016082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_39281ba9edecd502 : q11EdgeS001G016082F00AtanH1 = N3.frac (1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanH1_exact : hsum (-q11EdgeS001G016082F00AtanDown ^ 2) 1 5 = q11EdgeS001G016082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge8 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (-352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F00AtanH1 = N3.frac (1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39281ba9edecd502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F00AtanH2 = N3.frac (19115710915899404949773255625229823738233833378208185218764754004787473637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f99dc3faffb64c1f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-352633859542525101025 : Int) * (19115710915899404949773255625229823738233833378208185218764754004787473637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1348169383634556923811052851046274213124832434189762493533037427437234239126534530313589835585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH2) = N3.frac (-1348169383634556923811052851046274213124832434189762493533037427437234239126534530313589835585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1348169383634556923811052851046274213124832434189762493533037427437234239126534530313589835585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH2)) = N3.frac (1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH2)) = q11EdgeS001G016082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F00AtanDown ^ 2) 1 4 q11EdgeS001G016082F00AtanH2 q11EdgeS001G016082F00AtanH1 q11EdgeS001G016082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c8f366a0ce1296d : q11EdgeS001G016082F00AtanH0 = N3.frac (1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanH0_exact : hsum (-q11EdgeS001G016082F00AtanDown ^ 2) 0 6 = q11EdgeS001G016082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge8 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (-352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F00AtanH0 = N3.frac (1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4c8f366a0ce1296d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F00AtanH1 = N3.frac (1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39281ba9edecd502
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-352633859542525101025 : Int) * (1926046382560624150237321814825385516697909326411071135388367788380893846445748336779468605798591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-679189169540271703824320972681316901229471323185531716512967665333085645942717925364156100025113849599365483077655775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH1) = N3.frac (-679189169540271703824320972681316901229471323185531716512967665333085645942717925364156100025113849599365483077655775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-679189169540271703824320972681316901229471323185531716512967665333085645942717925364156100025113849599365483077655775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH1)) = N3.frac (1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082F00AtanDown ^ 2)) * q11EdgeS001G016082F00AtanH1)) = q11EdgeS001G016082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F00AtanDown ^ 2) 0 5 q11EdgeS001G016082F00AtanH1 q11EdgeS001G016082F00AtanH0 q11EdgeS001G016082F00AtanH1_exact hBridge33
theorem q11EdgeS001G016082F00AtanP0_exact : (q11EdgeS001G016082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e55e36c465a19141 : q11EdgeS001G016082F00AtanP1 = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanP1_exact : (q11EdgeS001G016082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G016082F00AtanP1 = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e55e36c465a19141
  have hBridge2 : q11EdgeS001G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge10 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (352633859542525101025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F00AtanP0 * (q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (352633859542525101025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (352633859542525101025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F00AtanP0 * (q11EdgeS001G016082F00AtanDown ^ 2)) = q11EdgeS001G016082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00AtanDown ^ 2) 0 q11EdgeS001G016082F00AtanP0 q11EdgeS001G016082F00AtanP1 q11EdgeS001G016082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_535394b6d8919e7c : q11EdgeS001G016082F00AtanP2 = N3.frac (124350638895857321251954696192186456050625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanP2_exact : (q11EdgeS001G016082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G016082F00AtanP2 = N3.frac (124350638895857321251954696192186456050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_535394b6d8919e7c
  have hBridge2 : q11EdgeS001G016082F00AtanP1 = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e55e36c465a19141
  have hBridge3 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge10 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (352633859542525101025 : Int) * (352633859542525101025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (124350638895857321251954696192186456050625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F00AtanP1 * (q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (124350638895857321251954696192186456050625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124350638895857321251954696192186456050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (124350638895857321251954696192186456050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F00AtanP1 * (q11EdgeS001G016082F00AtanDown ^ 2)) = q11EdgeS001G016082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00AtanDown ^ 2) 1 q11EdgeS001G016082F00AtanP1 q11EdgeS001G016082F00AtanP2 q11EdgeS001G016082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac405ab694e9c0ea : q11EdgeS001G016082F00AtanP3 = N3.frac (43850245730425009235977783477625916675054932996377050639390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanP3_exact : (q11EdgeS001G016082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G016082F00AtanP3 = N3.frac (43850245730425009235977783477625916675054932996377050639390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac405ab694e9c0ea
  have hBridge2 : q11EdgeS001G016082F00AtanP2 = N3.frac (124350638895857321251954696192186456050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_535394b6d8919e7c
  have hBridge3 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge10 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124350638895857321251954696192186456050625 : Int) * (352633859542525101025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (43850245730425009235977783477625916675054932996377050639390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F00AtanP2 * (q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (43850245730425009235977783477625916675054932996377050639390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43850245730425009235977783477625916675054932996377050639390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (43850245730425009235977783477625916675054932996377050639390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F00AtanP2 * (q11EdgeS001G016082F00AtanDown ^ 2)) = q11EdgeS001G016082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00AtanDown ^ 2) 2 q11EdgeS001G016082F00AtanP2 q11EdgeS001G016082F00AtanP3 q11EdgeS001G016082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_848763482f74c642 : q11EdgeS001G016082F00AtanP4 = N3.frac (15463081393807903711863390477917072201391646330791282007290798859298814672562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanP4_exact : (q11EdgeS001G016082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G016082F00AtanP4 = N3.frac (15463081393807903711863390477917072201391646330791282007290798859298814672562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_848763482f74c642
  have hBridge2 : q11EdgeS001G016082F00AtanP3 = N3.frac (43850245730425009235977783477625916675054932996377050639390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac405ab694e9c0ea
  have hBridge3 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge10 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43850245730425009235977783477625916675054932996377050639390625 : Int) * (352633859542525101025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15463081393807903711863390477917072201391646330791282007290798859298814672562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F00AtanP3 * (q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (15463081393807903711863390477917072201391646330791282007290798859298814672562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15463081393807903711863390477917072201391646330791282007290798859298814672562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15463081393807903711863390477917072201391646330791282007290798859298814672562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F00AtanP3 * (q11EdgeS001G016082F00AtanDown ^ 2)) = q11EdgeS001G016082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00AtanDown ^ 2) 3 q11EdgeS001G016082F00AtanP3 q11EdgeS001G016082F00AtanP4 q11EdgeS001G016082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3dc0ebb760c803db : q11EdgeS001G016082F00AtanP5 = N3.frac (5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanP5_exact : (q11EdgeS001G016082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G016082F00AtanP5 = N3.frac (5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3dc0ebb760c803db
  have hBridge2 : q11EdgeS001G016082F00AtanP4 = N3.frac (15463081393807903711863390477917072201391646330791282007290798859298814672562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_848763482f74c642
  have hBridge3 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge10 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15463081393807903711863390477917072201391646330791282007290798859298814672562890625 : Int) * (352633859542525101025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F00AtanP4 * (q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F00AtanP4 * (q11EdgeS001G016082F00AtanDown ^ 2)) = q11EdgeS001G016082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00AtanDown ^ 2) 4 q11EdgeS001G016082F00AtanP4 q11EdgeS001G016082F00AtanP5 q11EdgeS001G016082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0259c9d0fff44871 : q11EdgeS001G016082F00AtanP6 = N3.frac (1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanP6_exact : (q11EdgeS001G016082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G016082F00AtanP6 = N3.frac (1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0259c9d0fff44871
  have hBridge2 : q11EdgeS001G016082F00AtanP5 = N3.frac (5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3dc0ebb760c803db
  have hBridge3 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18778547855 : Int) * (18778547855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352633859542525101025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F00AtanDown ^ 2) = (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanDown) := pow_two q11EdgeS001G016082F00AtanDown
  have hBridge10 : (q11EdgeS001G016082F00AtanDown ^ 2) = N3.frac (352633859542525101025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5452806072318689585948242235773909862389344043622342368991831376142044489805717732183606406994150390625 : Int) * (352633859542525101025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F00AtanP5 * (q11EdgeS001G016082F00AtanDown ^ 2)) = N3.frac (1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F00AtanP5 * (q11EdgeS001G016082F00AtanDown ^ 2)) = q11EdgeS001G016082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F00AtanDown ^ 2) 5 q11EdgeS001G016082F00AtanP5 q11EdgeS001G016082F00AtanP6 q11EdgeS001G016082F00AtanP5_exact hBridge19
def q11EdgeS001G016082F00AtanSeries : QI := ⟨((128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Rat) / (9009 * 2 ^ 507)), ((128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G016082F00AtanShifted : QI := ⟨((128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Rat) / (9009 * 2 ^ 507)), ((128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G016082F00AtanPositive : QI := ⟨((553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221 : Rat) / (859165191650390625 * 2 ^ 507)), ((553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G016082F00AtanValue : QI := ⟨((1689566327051 : Rat) / 1099511627776), ((1689566327053 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c4a97e76ef6cd5f5 : q11EdgeS001G016082F00AtanSeries.lo = N3.frac (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da5aabc967c4473e : q11EdgeS001G016082F00AtanSeries.hi = N3.frac (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanSeries_exact : atser q11EdgeS001G016082F00AtanRatio = q11EdgeS001G016082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082F00AtanRatio q11EdgeS001G016082F00AtanDown q11EdgeS001G016082F00AtanUp q11EdgeS001G016082F00AtanH0 q11EdgeS001G016082F00AtanP6 q11EdgeS001G016082F00AtanSeries
    q11EdgeS001G016082F00AtanDown_exact q11EdgeS001G016082F00AtanUp_exact q11EdgeS001G016082F00AtanH0_exact q11EdgeS001G016082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F00AtanDown = N3.frac (18778547855) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G016082F00AtanUp = N3.frac (37557095711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082F00AtanH0 = N3.frac (1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4c8f366a0ce1296d
  have hBridge7 : q11EdgeS001G016082F00AtanP6 = N3.frac (1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0259c9d0fff44871
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18778547855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18778547855 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (18778547855 : Int) * (1746878589652947670319175665548888242581667124800497958900329741399773166363501567112081380836630664651456199143010247457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (32803843192672785668899403359661272705366684848746408249039665224155415090701890503381714358695148873117827131043427920626666554735 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanH0) = N3.frac (32803843192672785668899403359661272705366684848746408249039665224155415090701890503381714358695148873117827131043427920626666554735) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18778547855 : Int) * (1922844050618656751770471357479927225676925667733233653346484738330680825331103865746525219111016802475789879132871337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36108219022244488168940652362343625609291533420806357533263444554769842693211030162896619127040589583000702724221290322136976318359375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanP6) = N3.frac (36108219022244488168940652362343625609291533420806357533263444554769842693211030162896619127040589583000702724221290322136976318359375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36108219022244488168940652362343625609291533420806357533263444554769842693211030162896619127040589583000702724221290322136976318359375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36108219022244488168940652362343625609291533420806357533263444554769842693211030162896619127040589583000702724221290322136976318359375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanP6) / (13 : Rat)) = N3.frac (36108219022244488168940652362343625609291533420806357533263444554769842693211030162896619127040589583000702724221290322136976318359375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((32803843192672785668899403359661272705366684848746408249039665224155415090701890503381714358695148873117827131043427920626666554735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36108219022244488168940652362343625609291533420806357533263444554769842693211030162896619127040589583000702724221290322136976318359375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanH0) - ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanP6) / (13 : Rat))) = N3.frac (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((32803843192672785668899403359661272705366684848746408249039665224155415090701890503381714358695148873117827131043427920626666554735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36108219022244488168940652362343625609291533420806357533263444554769842693211030162896619127040589583000702724221290322136976318359375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (128886592309188094193112109001529079544635557505583868190006708306859725824246986752829790667827617902950949773841067578195747823628683844983805678124312795 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanH0) + ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanP6) / (13 : Rat))) = N3.frac (128886592309188094193112109001529079544635557505583868190006708306859725824246986752829790667827617902950949773841067578195747823628683844983805678124312795) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37557095711 : Int) * 549755813888 - (18778547855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G016082F00AtanUp - q11EdgeS001G016082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((128886592309188094193112109001529079544635557505583868190006708306859725824246986752829790667827617902950949773841067578195747823628683844983805678124312795 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanH0) + ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G016082F00AtanUp - q11EdgeS001G016082F00AtanDown)) = N3.frac (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082F00AtanSeries.lo = N3.frac (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4a97e76ef6cd5f5
  have hBridge52 : q11EdgeS001G016082F00AtanSeries.hi = N3.frac (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da5aabc967c4473e
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanH0) - ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanP6) / (13 : Rat))) = q11EdgeS001G016082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanH0) + ((q11EdgeS001G016082F00AtanDown * q11EdgeS001G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G016082F00AtanUp - q11EdgeS001G016082F00AtanDown)) = q11EdgeS001G016082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f9ee33890ff4db6 : q11EdgeS001G016082F00AtanShifted.lo = N3.frac (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3df949b664386377 : q11EdgeS001G016082F00AtanShifted.hi = N3.frac (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanShifted_exact : atanS q11EdgeS001G016082F00AtanReduced = q11EdgeS001G016082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082F00AtanReduced q11EdgeS001G016082F00AtanRatio q11EdgeS001G016082F00AtanIndex q11EdgeS001G016082F00AtanSeries q11EdgeS001G016082F00AtanShifted
    q11EdgeS001G016082F00AtanIndex_exact q11EdgeS001G016082F00AtanRatio_exact q11EdgeS001G016082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F00AtanSeries.lo = N3.frac (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4a97e76ef6cd5f5
  have hBridge5 : q11EdgeS001G016082F00AtanSeries.hi = N3.frac (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da5aabc967c4473e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082F00AtanSeries.lo) = N3.frac (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082F00AtanSeries.hi) = N3.frac (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082F00AtanShifted.lo = N3.frac (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f9ee33890ff4db6
  have hBridge17 : q11EdgeS001G016082F00AtanShifted.hi = N3.frac (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3df949b664386377
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082F00AtanSeries.lo) = q11EdgeS001G016082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082F00AtanSeries.hi) = q11EdgeS001G016082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bb1c7549006fc2cf : q11EdgeS001G016082F00AtanPositive.lo = N3.frac (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b617dd6b519d19b3 : q11EdgeS001G016082F00AtanPositive.hi = N3.frac (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F00AtanPositive_exact : atanP q11EdgeS001G016082F00AtanMagnitude = q11EdgeS001G016082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082F00AtanMagnitude q11EdgeS001G016082F00AtanReduced q11EdgeS001G016082F00AtanShifted q11EdgeS001G016082F00AtanPositive
    q11EdgeS001G016082F00AtanReduced_exact q11EdgeS001G016082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F00AtanMagnitude = N3.frac (1312797019132832697) (44842493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44842493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44842493749999999 rfl
  have hInt7 : (1 : Int) * 44842493750000000 < (1312797019132832697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267954525382832696 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082F00AtanShifted.lo = N3.frac (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f9ee33890ff4db6
  have hBridge24 : q11EdgeS001G016082F00AtanShifted.hi = N3.frac (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3df949b664386377
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (128886592312621179238253316766728885384870742472440450302710410101060182983581090023707142776185019963802878383237903616095253715433504500854741733095549147 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082F00AtanShifted.hi) = N3.frac (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (128886592309188094143066117436698218942483813331375603095528642985622114283143852599918788695037130097176235663762810416156773847857975458501956500878219045 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082F00AtanShifted.lo) = N3.frac (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082F00AtanPositive.lo = N3.frac (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb1c7549006fc2cf
  have hBridge46 : q11EdgeS001G016082F00AtanPositive.hi = N3.frac (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b617dd6b519d19b3
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082F00AtanShifted.hi) = q11EdgeS001G016082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082F00AtanShifted.lo) = q11EdgeS001G016082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082F00AtanValue_exact : atanI q11EdgeS001G016082F00AtanArgument = q11EdgeS001G016082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082F00AtanArgument q11EdgeS001G016082F00AtanMagnitude q11EdgeS001G016082F00AtanPositive q11EdgeS001G016082F00AtanValue
    q11EdgeS001G016082F00AtanMagnitude_exact q11EdgeS001G016082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F00AtanArgument = N3.frac (1312797019132832697) (44842493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44842493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44842493749999999 rfl
  have hInt7 : (0 : Int) * 44842493750000000 ≤ (1312797019132832697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1312797019132832697 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082F00AtanPositive.lo = N3.frac (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb1c7549006fc2cf
  have hBridge10 : q11EdgeS001G016082F00AtanPositive.hi = N3.frac (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b617dd6b519d19b3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1689566327051 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33459781250389779919692483220204279536401099060335828630961037952092421617532963959354212326632851282107919343905776769291205929776310373865866052987985742201263275114496 rfl
  have hInt13 : (553171624200178721889002480694466888388544469632542872287422358086312275742311719231042478545664419366530074031087159018795340103364745323501951588957774787305082268851221 : Int) * 1099511627776 < ((1689566327051 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326525277179008927440522677652840651644259645480703852624592818678499245518816072477942910009354338070581755183745452231221956475275954103886046850487214257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G016082F00AtanPositive.lo) = N3.frac (1689566327051) 1099511627776 := root129_rdn_cert (1689566327051 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1689566327053 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33459788477131132871834145409093227023438364851249974666879243747979503091495517676773534423743987238059188283418493349493071237941282338328177864427327210190240871350271 rfl
  have hInt17 : (553171624200506126398934119789908127305974792066724614506876779430957902758479209185256795722398018669603042140885981264686222240229488536905166017031594354589776891962347 : Int) * 1099511627776 ≤ (1689566327053 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326525269952267574488381015463951704157222379689789706588674612882612164044853518760523587912243202114630486244232735651020091167110982139423735039047872789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G016082F00AtanPositive.hi) = N3.frac (1689566327053) 1099511627776 := root129_rup_cert (1689566327053 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082F00AtanValue.lo = N3.frac (1689566327051) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082F00AtanValue.hi = N3.frac (1689566327053) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689566327051 : Int) * 1099511627776 = (1689566327051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082F00AtanPositive.lo) = q11EdgeS001G016082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689566327053 : Int) * 1099511627776 = (1689566327053 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082F00AtanPositive.hi) = q11EdgeS001G016082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082F00 : EV := ⟨⟨((94382313281 : Rat) / 274877906944), ((47191156641 : Rat) / 137438953472)⟩, ⟨((2343820171099 : Rat) / 2199023255552), ((2343820171101 : Rat) / 2199023255552)⟩, ⟨((1689566327051 : Rat) / 1099511627776), ((1689566327053 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082F00AtU_exact : edge q11EdgeS001G016082F00U q11EdgeS001G016082Y = q11EdgeS001G016082F00 := by
  refine q11Edge082_exact q11EdgeS001G016082F00U q11EdgeS001G016082Y q11EdgeS001G016082F00LogArgument q11EdgeS001G016082F00AtanArgument q11EdgeS001G016082F00LogValue q11EdgeS001G016082F00AtanValue q11EdgeS001G016082F00
    q11EdgeS001G016082F00LogArgument_exact q11EdgeS001G016082F00AtanArgument_exact q11EdgeS001G016082F00LogValue_exact q11EdgeS001G016082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F00U = N3.frac (227113884309980056581) (78271896254945845000) := rfl
  have hBridge5 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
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
  have hInt17 : 0 < (78271896254945845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78271896254945844999 rfl
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (227113884309980056581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227113884309980056581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082F00LogValue.lo = N3.frac (2343820171099) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082F00LogValue.hi = N3.frac (2343820171101) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2343820171099 : Int) * (2199023255552 : Int) = (2343820171099 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.lo) = N3.frac (2343820171099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2343820171101 : Int) * (2199023255552 : Int) = (2343820171101 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.hi) = N3.frac (2343820171101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082F00AtanValue.lo = N3.frac (1689566327051) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082F00AtanValue.hi = N3.frac (1689566327053) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2343820171099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144796915547 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.lo) - (1 : Rat)) = N3.frac (144796915547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227113884309980056581 : Int) * (144796915547 : Int) * (172121720120779408653355581440000 : Int) = (32885389925983310622013338564807 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.lo) - (1 : Rat))) = N3.frac (32885389925983310622013338564807) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1689566327051 : Int) * (1075760750754871304083472384 : Int) = (163840444634401521920078125 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082F00AtanValue.lo) = N3.frac (163840444634401521920078125) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((32885389925983310622013338564807 : Int) * 1075760750754871304083472384 + (163840444634401521920078125 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (59099861067487554129225838564807 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F00AtanValue.lo)) = N3.frac (59099861067487554129225838564807) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2343820171101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (144796915549 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.hi) - (1 : Rat)) = N3.frac (144796915549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227113884309980056581 : Int) * (144796915549 : Int) * (172121720120779408653355581440000 : Int) = (32885389926437538390633298677969 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.hi) - (1 : Rat))) = N3.frac (32885389926437538390633298677969) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1689566327053 : Int) * (1075760750754871304083472384 : Int) = (163840444634595465705546875 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082F00AtanValue.hi) = N3.frac (163840444634595465705546875) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((32885389926437538390633298677969 : Int) * 1075760750754871304083472384 + (163840444634595465705546875 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (59099861067972812903520798677969 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F00AtanValue.hi)) = N3.frac (59099861067972812903520798677969) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (377529253124 : Int) * 172121720120779408653355581440000 ≤ (59099861067487554129225838564807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32676409586296737669583818719232 rfl
  have hInt80 : (59099861067487554129225838564807 : Int) * 1099511627776 < ((377529253124 : Int)+1) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139445310534482670983771762720767 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F00AtanValue.lo))) = N3.frac (377529253124) 1099511627776 := root129_rdn_cert (377529253124 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((377529253128 : Int)-1) * 172121720120779408653355581440000 < (59099861067972812903520798677969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49858914041596692485260856786943 rfl
  have hInt84 : (59099861067972812903520798677969 : Int) * 1099511627776 ≤ (377529253128 : Int) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122262806079182716168094724653056 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F00AtanValue.hi))) = N3.frac (377529253128) 1099511627776 := root129_rup_cert (377529253128 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082F00.g.lo = N3.frac (94382313281) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (377529253124 : Int) * 274877906944 = (94382313281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F00AtanValue.lo))) = q11EdgeS001G016082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082F00.g.hi = N3.frac (47191156641) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (377529253128 : Int) * 137438953472 = (47191156641 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F00AtanValue.hi))) = q11EdgeS001G016082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082F00.l.lo = N3.frac (2343820171099) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2343820171099 : Int) * 2199023255552 = (2343820171099 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.lo) = q11EdgeS001G016082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082F00.l.hi = N3.frac (2343820171101) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2343820171101 : Int) * 2199023255552 = (2343820171101 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F00LogValue.hi) = q11EdgeS001G016082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082F00.a.lo = N3.frac (1689566327051) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689566327051 : Int) * 1099511627776 = (1689566327051 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082F00AtanValue.lo = q11EdgeS001G016082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082F00.a.hi = N3.frac (1689566327053) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689566327053 : Int) * 1099511627776 = (1689566327053 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082F00AtanValue.hi = q11EdgeS001G016082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082F00_exact : edge (q11EdgeS001G016082X + frequencyEdge 0) q11EdgeS001G016082Y = q11EdgeS001G016082F00 := by
  rw [q11EdgeS001G016082F00U_exact]
  exact q11EdgeS001G016082F00AtU_exact

end Li2Lean.P0.Q11Data
end
