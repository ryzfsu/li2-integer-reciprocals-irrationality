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
def q11EdgeS001G016082P04U : Rat := ((129274013991297750331 : Rat) / 78271896254945845000)
def q11EdgeS001G016082P04LogArgument : Rat := ((16771953400497364146843688917301610609561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082P04AtanArgument : Rat := ((129274013991297750331 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082P04U_exact : q11EdgeS001G016082X - pinnedEdge 4 = q11EdgeS001G016082P04U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (24 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (129274013991297750331 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 4) = N3.frac (129274013991297750331) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P04U = N3.frac (129274013991297750331) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129274013991297750331 : Int) * 78271896254945845000 = (129274013991297750331 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 4) = q11EdgeS001G016082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P04LogArgument_exact : q11EdgeS001G016082P04U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P04LogArgument := by
  have hBridge1 : q11EdgeS001G016082P04U = N3.frac (129274013991297750331) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129274013991297750331 : Int) * (129274013991297750331 : Int) * (6126489743345005395941623882764025000000 : Int) = (16711770693422246508992126417301610609561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082P04U * q11EdgeS001G016082P04U) = N3.frac (16711770693422246508992126417301610609561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04U ^ 2) = (q11EdgeS001G016082P04U * q11EdgeS001G016082P04U) := pow_two q11EdgeS001G016082P04U
  have hBridge8 : (q11EdgeS001G016082P04U ^ 2) = N3.frac (16711770693422246508992126417301610609561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16711770693422246508992126417301610609561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (16771953400497364146843688917301610609561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P04U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (16771953400497364146843688917301610609561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P04LogArgument = N3.frac (16771953400497364146843688917301610609561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16771953400497364146843688917301610609561 : Int) * 6126489743345005395941623882764025000000 = (16771953400497364146843688917301610609561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082P04U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P04AtanArgument_exact : q11EdgeS001G016082P04U / q11EdgeS001G016082Y = q11EdgeS001G016082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P04U = N3.frac (129274013991297750331) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129274013991297750331 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (129274013991297750331 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P04U / q11EdgeS001G016082Y) = N3.frac (129274013991297750331) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P04AtanArgument = N3.frac (129274013991297750331) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129274013991297750331 : Int) * 7757751418750000000 = (129274013991297750331 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082P04U / q11EdgeS001G016082Y) = q11EdgeS001G016082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P04LogK : Int := 2
def q11EdgeS001G016082P04LogDown : Rat := ((752509126633 : Rat) / 1099511627776)
def q11EdgeS001G016082P04LogUp : Rat := ((376254563317 : Rat) / 549755813888)
def q11EdgeS001G016082P04LogY : Rat := ((-347002501143 : Rat) / 1852020754409)
theorem q11EdgeS001G016082P04LogK_exact : logRed q11EdgeS001G016082P04LogArgument = q11EdgeS001G016082P04LogK := by
  have hBridge1 : q11EdgeS001G016082P04LogArgument = N3.frac (16771953400497364146843688917301610609561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2313671009017909056327021526097185671959 : Int) * 16771953400497364146843688917301610609561 + (6333934107942053567697166218118431929975 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P04LogArgument.num = (16771953400497364146843688917301610609561 : Int) ∧ q11EdgeS001G016082P04LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (-2313671009017909056327021526097185671959) (6333934107942053567697166218118431929975) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16771953400497364146843688917301610609561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16771953400497364146843688917301610609561 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16771953400497364146843688917301610609561 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12252979486690010791883247765528050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16771953400497364146843688917301610609561 : Int) * 1 * (12252979486690010791883247765528050000000 : Int) = (16771953400497364146843688917301610609561 : Int) * 6126489743345005395941623882764025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P04LogArgument / pow2z (1 : Int)) = N3.frac (16771953400497364146843688917301610609561) (12252979486690010791883247765528050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12252979486690010791883247765528050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12252979486690010791883247765528049999999 rfl
  have hInt41 : (4 : Int) * 12252979486690010791883247765528050000000 < (16771953400497364146843688917301610609561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1303942254732049272998075689792631828682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G016082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16771953400497364146843688917301610609561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G016082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G016082P04LogDown_exact : rdn (q11EdgeS001G016082P04LogArgument / pow2z q11EdgeS001G016082P04LogK) = q11EdgeS001G016082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogArgument = N3.frac (16771953400497364146843688917301610609561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24505958973380021583766495531056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16771953400497364146843688917301610609561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (16771953400497364146843688917301610609561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P04LogArgument / pow2z q11EdgeS001G016082P04LogK) = N3.frac (16771953400497364146843688917301610609561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24505958973380021583766495531056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752509126633 : Int) * 24505958973380021583766495531056100000000 ≤ (16771953400497364146843688917301610609561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1745963082710891412741591737815398766336 rfl
  have hInt18 : (16771953400497364146843688917301610609561 : Int) * 1099511627776 < ((752509126633 : Int)+1) * 24505958973380021583766495531056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22759995890669130171024903793240701233663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P04LogArgument / pow2z q11EdgeS001G016082P04LogK)) = N3.frac (752509126633) 1099511627776 := root129_rdn_cert (752509126633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P04LogDown = N3.frac (752509126633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752509126633 : Int) * 1099511627776 = (752509126633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P04LogArgument / pow2z q11EdgeS001G016082P04LogK)) = q11EdgeS001G016082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P04LogUp_exact : rup (q11EdgeS001G016082P04LogArgument / pow2z q11EdgeS001G016082P04LogK) = q11EdgeS001G016082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogArgument = N3.frac (16771953400497364146843688917301610609561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24505958973380021583766495531056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16771953400497364146843688917301610609561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (16771953400497364146843688917301610609561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P04LogArgument / pow2z q11EdgeS001G016082P04LogK) = N3.frac (16771953400497364146843688917301610609561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24505958973380021583766495531056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752509126634 : Int)-1) * 24505958973380021583766495531056100000000 < (16771953400497364146843688917301610609561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1745963082710891412741591737815398766335 rfl
  have hInt18 : (16771953400497364146843688917301610609561 : Int) * 1099511627776 ≤ (752509126634 : Int) * 24505958973380021583766495531056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22759995890669130171024903793240701233664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P04LogArgument / pow2z q11EdgeS001G016082P04LogK)) = N3.frac (752509126634) 1099511627776 := root129_rup_cert (752509126634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P04LogUp = N3.frac (376254563317) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752509126634 : Int) * 549755813888 = (376254563317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P04LogArgument / pow2z q11EdgeS001G016082P04LogK)) = q11EdgeS001G016082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P04LogY_exact : logCoordinate q11EdgeS001G016082P04LogDown = q11EdgeS001G016082P04LogY := by
  have hBridge1 : q11EdgeS001G016082P04LogDown = N3.frac (752509126633) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752509126633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347002501143 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P04LogDown - (1 : Rat)) = N3.frac (-347002501143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752509126633 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852020754409 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P04LogDown + (1 : Rat)) = N3.frac (1852020754409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347002501143 : Int) * 1099511627776 * (1852020754409 : Int) = (-347002501143 : Int) * 1099511627776 * (1852020754409 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P04LogDown - (1 : Rat)) / (q11EdgeS001G016082P04LogDown + (1 : Rat))) = N3.frac (-347002501143) (1852020754409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P04LogDown = ((q11EdgeS001G016082P04LogDown - (1 : Rat)) / (q11EdgeS001G016082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P04LogDown = N3.frac (-347002501143) (1852020754409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt23 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347002501143 : Int) * 1852020754409 = (-347002501143 : Int) * 1852020754409 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P04LogDown = q11EdgeS001G016082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P04LogH0 : Rat := ((26423005759048878766884803164659524650442979639973777645663879343974874183442288422959053644829312189201530972232683073354196 : Rat) / 26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055)
def q11EdgeS001G016082P04LogH1 : Rat := ((7777016354272243864888028354799403272674967868816732383199271993600480729557125235396674862788192727 : Rat) / 22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965)
def q11EdgeS001G016082P04LogH2 : Rat := ((455325352641964289129784838904198177780908663907486795473553687817094422176 : Rat) / 2219411259131821418153950445382863964219072698341551772574920559333187877255)
def q11EdgeS001G016082P04LogH3 : Rat := ((19006778323578252684490463300650486004071995617905 : Rat) / 129412456813540007605334742876403399690424280766571)
def q11EdgeS001G016082P04LogH4 : Rat := ((38813486244573975869090132 : Rat) / 339568106601406467800988819)
def q11EdgeS001G016082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P04LogP1 : Rat := ((120410735799497716306449 : Rat) / 3429980874761681492939281)
def q11EdgeS001G016082P04LogP2 : Rat := ((14498745295776440941758617039257207234878989601 : Rat) / 11764768801230909782303158443309399971856752796961)
def q11EdgeS001G016082P04LogP3 : Rat := ((1745804589233947402763382246970782073564902727801526357308682800236849 : Rat) / 40352931984214934875526371734233890258528594515300941319544010169694325041)
def q11EdgeS001G016082P04LogP4 : Rat := ((210213615151799475927939096183313535520297920408919627106792017872518918602748569986666139201 : Rat) / 138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521)
def q11EdgeS001G016082P04LogP5 : Rat := ((25311976075500616719484380050706563131752177062052821508995555675008056473721490006996353134304148004581416608007249 : Rat) / 474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401)
def q11EdgeS001G016082P04LogP6 : Rat := ((3047833663790311819712619403105177577303311670096569051023107946847786525852271270427475202247001417140064741754531703420248425050497448801 : Rat) / 1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681)
theorem q11EdgeS001G016082P04LogH6_exact : hsum (q11EdgeS001G016082P04LogY ^ 2) 6 0 = q11EdgeS001G016082P04LogH6 := by
  have hBridge1 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt2 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge6 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge8 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P04LogH5_exact : hsum (q11EdgeS001G016082P04LogY ^ 2) 5 1 = q11EdgeS001G016082P04LogH5 := by
  have hBridge1 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt2 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge6 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge8 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120410735799497716306449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3429980874761681492939281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH6)) = q11EdgeS001G016082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 5 0 q11EdgeS001G016082P04LogH6 q11EdgeS001G016082P04LogH5 q11EdgeS001G016082P04LogH6_exact hBridge32
theorem q11EdgeS001G016082P04LogH4_exact : hsum (q11EdgeS001G016082P04LogY ^ 2) 4 2 = q11EdgeS001G016082P04LogH4 := by
  have hBridge1 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt2 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge6 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge8 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogH4 = N3.frac (38813486244573975869090132) (339568106601406467800988819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37729789622378496422332091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120410735799497716306449 : Int) * (1 : Int) * (37729789622378496422332091 : Int) = (120410735799497716306449 : Int) * 3429980874761681492939281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH5) = N3.frac (120410735799497716306449) (37729789622378496422332091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37729789622378496422332091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339568106601406467800988819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37729789622378496422332091 + (120410735799497716306449 : Int) * 9) * (339568106601406467800988819 : Int) = (38813486244573975869090132 : Int) * 9 * 37729789622378496422332091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH5)) = N3.frac (38813486244573975869090132) (339568106601406467800988819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339568106601406467800988819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339568106601406467800988819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38813486244573975869090132 : Int) * 339568106601406467800988819 = (38813486244573975869090132 : Int) * 339568106601406467800988819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH5)) = q11EdgeS001G016082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 4 1 q11EdgeS001G016082P04LogH5 q11EdgeS001G016082P04LogH4 q11EdgeS001G016082P04LogH5_exact hBridge32
theorem q11EdgeS001G016082P04LogH3_exact : hsum (q11EdgeS001G016082P04LogY ^ 2) 3 3 = q11EdgeS001G016082P04LogH3 := by
  have hBridge1 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt2 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge6 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge8 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogH3 = N3.frac (19006778323578252684490463300650486004071995617905) (129412456813540007605334742876403399690424280766571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P04LogH4 = N3.frac (38813486244573975869090132) (339568106601406467800988819) := rfl
  have hInt19 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339568106601406467800988819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129412456813540007605334742876403399690424280766571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120410735799497716306449 : Int) * (38813486244573975869090132 : Int) * (129412456813540007605334742876403399690424280766571 : Int) = (519284493072537312299785746878571762582812651252 : Int) * 3429980874761681492939281 * 339568106601406467800988819 := rfl
  have hBridge23 : ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH4) = N3.frac (519284493072537312299785746878571762582812651252) (129412456813540007605334742876403399690424280766571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129412456813540007605334742876403399690424280766571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129412456813540007605334742876403399690424280766571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129412456813540007605334742876403399690424280766571 + (519284493072537312299785746878571762582812651252 : Int) * 7) * (129412456813540007605334742876403399690424280766571 : Int) = (19006778323578252684490463300650486004071995617905 : Int) * 7 * 129412456813540007605334742876403399690424280766571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH4)) = N3.frac (19006778323578252684490463300650486004071995617905) (129412456813540007605334742876403399690424280766571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129412456813540007605334742876403399690424280766571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129412456813540007605334742876403399690424280766571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19006778323578252684490463300650486004071995617905 : Int) * 129412456813540007605334742876403399690424280766571 = (19006778323578252684490463300650486004071995617905 : Int) * 129412456813540007605334742876403399690424280766571 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH4)) = q11EdgeS001G016082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 3 2 q11EdgeS001G016082P04LogH4 q11EdgeS001G016082P04LogH3 q11EdgeS001G016082P04LogH4_exact hBridge32
theorem q11EdgeS001G016082P04LogH2_exact : hsum (q11EdgeS001G016082P04LogY ^ 2) 2 4 = q11EdgeS001G016082P04LogH2 := by
  have hBridge1 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt2 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge6 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge8 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogH2 = N3.frac (455325352641964289129784838904198177780908663907486795473553687817094422176) (2219411259131821418153950445382863964219072698341551772574920559333187877255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P04LogH3 = N3.frac (19006778323578252684490463300650486004071995617905) (129412456813540007605334742876403399690424280766571) := rfl
  have hInt19 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129412456813540007605334742876403399690424280766571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443882251826364283630790089076572792843814539668310354514984111866637575451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120410735799497716306449 : Int) * (19006778323578252684490463300650486004071995617905 : Int) * (443882251826364283630790089076572792843814539668310354514984111866637575451 : Int) = (2288620163120001099798949965525076987418824847835288191713915190091369345 : Int) * 3429980874761681492939281 * 129412456813540007605334742876403399690424280766571 := rfl
  have hBridge23 : ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH3) = N3.frac (2288620163120001099798949965525076987418824847835288191713915190091369345) (443882251826364283630790089076572792843814539668310354514984111866637575451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443882251826364283630790089076572792843814539668310354514984111866637575451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2219411259131821418153950445382863964219072698341551772574920559333187877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443882251826364283630790089076572792843814539668310354514984111866637575451 + (2288620163120001099798949965525076987418824847835288191713915190091369345 : Int) * 5) * (2219411259131821418153950445382863964219072698341551772574920559333187877255 : Int) = (455325352641964289129784838904198177780908663907486795473553687817094422176 : Int) * 5 * 443882251826364283630790089076572792843814539668310354514984111866637575451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH3)) = N3.frac (455325352641964289129784838904198177780908663907486795473553687817094422176) (2219411259131821418153950445382863964219072698341551772574920559333187877255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2219411259131821418153950445382863964219072698341551772574920559333187877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2219411259131821418153950445382863964219072698341551772574920559333187877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (455325352641964289129784838904198177780908663907486795473553687817094422176 : Int) * 2219411259131821418153950445382863964219072698341551772574920559333187877255 = (455325352641964289129784838904198177780908663907486795473553687817094422176 : Int) * 2219411259131821418153950445382863964219072698341551772574920559333187877255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH3)) = q11EdgeS001G016082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 2 3 q11EdgeS001G016082P04LogH3 q11EdgeS001G016082P04LogH2 q11EdgeS001G016082P04LogH3_exact hBridge32
theorem q11EdgeS001G016082P04LogH1_exact : hsum (q11EdgeS001G016082P04LogY ^ 2) 1 5 = q11EdgeS001G016082P04LogH1 := by
  have hBridge1 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt2 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge6 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge8 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogH1 = N3.frac (7777016354272243864888028354799403272674967868816732383199271993600480729557125235396674862788192727) (22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P04LogH2 = N3.frac (455325352641964289129784838904198177780908663907486795473553687817094422176) (2219411259131821418153950445382863964219072698341551772574920559333187877255) := rfl
  have hInt19 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2219411259131821418153950445382863964219072698341551772574920559333187877255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7612538172052889790353381604552658219013584765116173854317689153483277876343630646224937306995953655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120410735799497716306449 : Int) * (455325352641964289129784838904198177780908663907486795473553687817094422176 : Int) * (7612538172052889790353381604552658219013584765116173854317689153483277876343630646224937306995953655 : Int) = (54826060739784691511548916748915017887127701233519509627194280039067617737831529723912518597413024 : Int) * 3429980874761681492939281 * 2219411259131821418153950445382863964219072698341551772574920559333187877255 := rfl
  have hBridge23 : ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH2) = N3.frac (54826060739784691511548916748915017887127701233519509627194280039067617737831529723912518597413024) (7612538172052889790353381604552658219013584765116173854317689153483277876343630646224937306995953655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7612538172052889790353381604552658219013584765116173854317689153483277876343630646224937306995953655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7612538172052889790353381604552658219013584765116173854317689153483277876343630646224937306995953655 + (54826060739784691511548916748915017887127701233519509627194280039067617737831529723912518597413024 : Int) * 3) * (22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965 : Int) = (7777016354272243864888028354799403272674967868816732383199271993600480729557125235396674862788192727 : Int) * 3 * 7612538172052889790353381604552658219013584765116173854317689153483277876343630646224937306995953655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH2)) = N3.frac (7777016354272243864888028354799403272674967868816732383199271993600480729557125235396674862788192727) (22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7777016354272243864888028354799403272674967868816732383199271993600480729557125235396674862788192727 : Int) * 22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965 = (7777016354272243864888028354799403272674967868816732383199271993600480729557125235396674862788192727 : Int) * 22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH2)) = q11EdgeS001G016082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 1 4 q11EdgeS001G016082P04LogH2 q11EdgeS001G016082P04LogH1 q11EdgeS001G016082P04LogH2_exact hBridge32
theorem q11EdgeS001G016082P04LogH0_exact : hsum (q11EdgeS001G016082P04LogY ^ 2) 0 6 = q11EdgeS001G016082P04LogH0 := by
  have hBridge1 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt2 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge6 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge8 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P04LogH0 = N3.frac (26423005759048878766884803164659524650442979639973777645663879343974874183442288422959053644829312189201530972232683073354196) (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P04LogH1 = N3.frac (7777016354272243864888028354799403272674967868816732383199271993600480729557125235396674862788192727) (22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965) := rfl
  have hInt19 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120410735799497716306449 : Int) * (7777016354272243864888028354799403272674967868816732383199271993600480729557125235396674862788192727 : Int) * (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 : Int) = (312145420514216029596324294608534350393543417717363560519887461198807578281564779010323557700668604545191145676963468332141 : Int) * 3429980874761681492939281 * 22837614516158669371060144813657974657040754295348521562953067460449833629030891938674811920987860965 := rfl
  have hBridge23 : ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH1) = N3.frac (312145420514216029596324294608534350393543417717363560519887461198807578281564779010323557700668604545191145676963468332141) (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 + (312145420514216029596324294608534350393543417717363560519887461198807578281564779010323557700668604545191145676963468332141 : Int) * 1) * (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 : Int) = (26423005759048878766884803164659524650442979639973777645663879343974874183442288422959053644829312189201530972232683073354196 : Int) * 1 * 26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH1)) = N3.frac (26423005759048878766884803164659524650442979639973777645663879343974874183442288422959053644829312189201530972232683073354196) (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26423005759048878766884803164659524650442979639973777645663879343974874183442288422959053644829312189201530972232683073354196 : Int) * 26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 = (26423005759048878766884803164659524650442979639973777645663879343974874183442288422959053644829312189201530972232683073354196 : Int) * 26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P04LogY ^ 2) * q11EdgeS001G016082P04LogH1)) = q11EdgeS001G016082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 0 5 q11EdgeS001G016082P04LogH1 q11EdgeS001G016082P04LogH0 q11EdgeS001G016082P04LogH1_exact hBridge32
theorem q11EdgeS001G016082P04LogP0_exact : (q11EdgeS001G016082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P04LogP0 := by
  have hBridge1 : q11EdgeS001G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P04LogP1_exact : (q11EdgeS001G016082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P04LogP1 := by
  have hBridge1 : q11EdgeS001G016082P04LogP1 = N3.frac (120410735799497716306449) (3429980874761681492939281) := rfl
  have hBridge2 : q11EdgeS001G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt4 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge8 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge10 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120410735799497716306449 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1 * 3429980874761681492939281 := rfl
  have hBridge15 : (q11EdgeS001G016082P04LogP0 * (q11EdgeS001G016082P04LogY ^ 2)) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120410735799497716306449 : Int) * 3429980874761681492939281 = (120410735799497716306449 : Int) * 3429980874761681492939281 := rfl
  have hBridge19 : (q11EdgeS001G016082P04LogP0 * (q11EdgeS001G016082P04LogY ^ 2)) = q11EdgeS001G016082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 0 q11EdgeS001G016082P04LogP0 q11EdgeS001G016082P04LogP1 q11EdgeS001G016082P04LogP0_exact hBridge19
theorem q11EdgeS001G016082P04LogP2_exact : (q11EdgeS001G016082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P04LogP2 := by
  have hBridge1 : q11EdgeS001G016082P04LogP2 = N3.frac (14498745295776440941758617039257207234878989601) (11764768801230909782303158443309399971856752796961) := rfl
  have hBridge2 : q11EdgeS001G016082P04LogP1 = N3.frac (120410735799497716306449) (3429980874761681492939281) := rfl
  have hBridge3 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt4 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge8 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge10 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge9.trans hBridge8
  have hInt11 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11764768801230909782303158443309399971856752796961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120410735799497716306449 : Int) * (120410735799497716306449 : Int) * (11764768801230909782303158443309399971856752796961 : Int) = (14498745295776440941758617039257207234878989601 : Int) * 3429980874761681492939281 * 3429980874761681492939281 := rfl
  have hBridge15 : (q11EdgeS001G016082P04LogP1 * (q11EdgeS001G016082P04LogY ^ 2)) = N3.frac (14498745295776440941758617039257207234878989601) (11764768801230909782303158443309399971856752796961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11764768801230909782303158443309399971856752796961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11764768801230909782303158443309399971856752796961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14498745295776440941758617039257207234878989601 : Int) * 11764768801230909782303158443309399971856752796961 = (14498745295776440941758617039257207234878989601 : Int) * 11764768801230909782303158443309399971856752796961 := rfl
  have hBridge19 : (q11EdgeS001G016082P04LogP1 * (q11EdgeS001G016082P04LogY ^ 2)) = q11EdgeS001G016082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 1 q11EdgeS001G016082P04LogP1 q11EdgeS001G016082P04LogP2 q11EdgeS001G016082P04LogP1_exact hBridge19
theorem q11EdgeS001G016082P04LogP3_exact : (q11EdgeS001G016082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P04LogP3 := by
  have hBridge1 : q11EdgeS001G016082P04LogP3 = N3.frac (1745804589233947402763382246970782073564902727801526357308682800236849) (40352931984214934875526371734233890258528594515300941319544010169694325041) := rfl
  have hBridge2 : q11EdgeS001G016082P04LogP2 = N3.frac (14498745295776440941758617039257207234878989601) (11764768801230909782303158443309399971856752796961) := rfl
  have hBridge3 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt4 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge8 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge10 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge9.trans hBridge8
  have hInt11 : (11764768801230909782303158443309399971856752796961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40352931984214934875526371734233890258528594515300941319544010169694325041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14498745295776440941758617039257207234878989601 : Int) * (120410735799497716306449 : Int) * (40352931984214934875526371734233890258528594515300941319544010169694325041 : Int) = (1745804589233947402763382246970782073564902727801526357308682800236849 : Int) * 11764768801230909782303158443309399971856752796961 * 3429980874761681492939281 := rfl
  have hBridge15 : (q11EdgeS001G016082P04LogP2 * (q11EdgeS001G016082P04LogY ^ 2)) = N3.frac (1745804589233947402763382246970782073564902727801526357308682800236849) (40352931984214934875526371734233890258528594515300941319544010169694325041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40352931984214934875526371734233890258528594515300941319544010169694325041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40352931984214934875526371734233890258528594515300941319544010169694325041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1745804589233947402763382246970782073564902727801526357308682800236849 : Int) * 40352931984214934875526371734233890258528594515300941319544010169694325041 = (1745804589233947402763382246970782073564902727801526357308682800236849 : Int) * 40352931984214934875526371734233890258528594515300941319544010169694325041 := rfl
  have hBridge19 : (q11EdgeS001G016082P04LogP2 * (q11EdgeS001G016082P04LogY ^ 2)) = q11EdgeS001G016082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 2 q11EdgeS001G016082P04LogP2 q11EdgeS001G016082P04LogP3 q11EdgeS001G016082P04LogP2_exact hBridge19
theorem q11EdgeS001G016082P04LogP4_exact : (q11EdgeS001G016082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P04LogP4 := by
  have hBridge1 : q11EdgeS001G016082P04LogP4 = N3.frac (210213615151799475927939096183313535520297920408919627106792017872518918602748569986666139201) (138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521) := rfl
  have hBridge2 : q11EdgeS001G016082P04LogP3 = N3.frac (1745804589233947402763382246970782073564902727801526357308682800236849) (40352931984214934875526371734233890258528594515300941319544010169694325041) := rfl
  have hBridge3 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt4 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge8 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge10 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge9.trans hBridge8
  have hInt11 : (40352931984214934875526371734233890258528594515300941319544010169694325041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1745804589233947402763382246970782073564902727801526357308682800236849 : Int) * (120410735799497716306449 : Int) * (138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521 : Int) = (210213615151799475927939096183313535520297920408919627106792017872518918602748569986666139201 : Int) * 40352931984214934875526371734233890258528594515300941319544010169694325041 * 3429980874761681492939281 := rfl
  have hBridge15 : (q11EdgeS001G016082P04LogP3 * (q11EdgeS001G016082P04LogY ^ 2)) = N3.frac (210213615151799475927939096183313535520297920408919627106792017872518918602748569986666139201) (138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210213615151799475927939096183313535520297920408919627106792017872518918602748569986666139201 : Int) * 138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521 = (210213615151799475927939096183313535520297920408919627106792017872518918602748569986666139201 : Int) * 138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521 := rfl
  have hBridge19 : (q11EdgeS001G016082P04LogP3 * (q11EdgeS001G016082P04LogY ^ 2)) = q11EdgeS001G016082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 3 q11EdgeS001G016082P04LogP3 q11EdgeS001G016082P04LogP4 q11EdgeS001G016082P04LogP3_exact hBridge19
theorem q11EdgeS001G016082P04LogP5_exact : (q11EdgeS001G016082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P04LogP5 := by
  have hBridge1 : q11EdgeS001G016082P04LogP5 = N3.frac (25311976075500616719484380050706563131752177062052821508995555675008056473721490006996353134304148004581416608007249) (474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401) := rfl
  have hBridge2 : q11EdgeS001G016082P04LogP4 = N3.frac (210213615151799475927939096183313535520297920408919627106792017872518918602748569986666139201) (138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521) := rfl
  have hBridge3 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt4 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge8 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge10 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge9.trans hBridge8
  have hInt11 : (138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210213615151799475927939096183313535520297920408919627106792017872518918602748569986666139201 : Int) * (120410735799497716306449 : Int) * (474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401 : Int) = (25311976075500616719484380050706563131752177062052821508995555675008056473721490006996353134304148004581416608007249 : Int) * 138409784946416178006425120082775603982065177547566797351230711881514143206247829931362496490835521 * 3429980874761681492939281 := rfl
  have hBridge15 : (q11EdgeS001G016082P04LogP4 * (q11EdgeS001G016082P04LogY ^ 2)) = N3.frac (25311976075500616719484380050706563131752177062052821508995555675008056473721490006996353134304148004581416608007249) (474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25311976075500616719484380050706563131752177062052821508995555675008056473721490006996353134304148004581416608007249 : Int) * 474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401 = (25311976075500616719484380050706563131752177062052821508995555675008056473721490006996353134304148004581416608007249 : Int) * 474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401 := rfl
  have hBridge19 : (q11EdgeS001G016082P04LogP4 * (q11EdgeS001G016082P04LogY ^ 2)) = q11EdgeS001G016082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 4 q11EdgeS001G016082P04LogP4 q11EdgeS001G016082P04LogP5 q11EdgeS001G016082P04LogP4_exact hBridge19
theorem q11EdgeS001G016082P04LogP6_exact : (q11EdgeS001G016082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P04LogP6 := by
  have hBridge1 : q11EdgeS001G016082P04LogP6 = N3.frac (3047833663790311819712619403105177577303311670096569051023107946847786525852271270427475202247001417140064741754531703420248425050497448801) (1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681) := rfl
  have hBridge2 : q11EdgeS001G016082P04LogP5 = N3.frac (25311976075500616719484380050706563131752177062052821508995555675008056473721490006996353134304148004581416608007249) (474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401) := rfl
  have hBridge3 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hInt4 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge8 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge10 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge9.trans hBridge8
  have hInt11 : (474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25311976075500616719484380050706563131752177062052821508995555675008056473721490006996353134304148004581416608007249 : Int) * (120410735799497716306449 : Int) * (1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681 : Int) = (3047833663790311819712619403105177577303311670096569051023107946847786525852271270427475202247001417140064741754531703420248425050497448801 : Int) * 474742915246084777041608706728199823637262476768298437911708943323201211002922248071795092493248065175569815028285811000401 * 3429980874761681492939281 := rfl
  have hBridge15 : (q11EdgeS001G016082P04LogP5 * (q11EdgeS001G016082P04LogY ^ 2)) = N3.frac (3047833663790311819712619403105177577303311670096569051023107946847786525852271270427475202247001417140064741754531703420248425050497448801) (1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3047833663790311819712619403105177577303311670096569051023107946847786525852271270427475202247001417140064741754531703420248425050497448801 : Int) * 1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681 = (3047833663790311819712619403105177577303311670096569051023107946847786525852271270427475202247001417140064741754531703420248425050497448801 : Int) * 1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681 := rfl
  have hBridge19 : (q11EdgeS001G016082P04LogP5 * (q11EdgeS001G016082P04LogY ^ 2)) = q11EdgeS001G016082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04LogY ^ 2) 5 q11EdgeS001G016082P04LogP5 q11EdgeS001G016082P04LogP6 q11EdgeS001G016082P04LogP5_exact hBridge19
def q11EdgeS001G016082P04LogPositive : QI := ⟨((138412859635 : Rat) / 137438953472), ((1107302878681 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P04LogPositive_exact : logPos q11EdgeS001G016082P04LogArgument q11EdgeS001G016082P04LogK = q11EdgeS001G016082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P04LogArgument q11EdgeS001G016082P04LogK q11EdgeS001G016082P04LogDown q11EdgeS001G016082P04LogUp q11EdgeS001G016082P04LogY q11EdgeS001G016082P04LogH0 q11EdgeS001G016082P04LogP6 q11EdgeS001G016082P04LogPositive
    q11EdgeS001G016082P04LogDown_exact q11EdgeS001G016082P04LogUp_exact q11EdgeS001G016082P04LogY_exact q11EdgeS001G016082P04LogH0_exact q11EdgeS001G016082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P04LogDown = N3.frac (752509126633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082P04LogUp = N3.frac (376254563317) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082P04LogY = N3.frac (-347002501143) (1852020754409) := rfl
  have hBridge7 : q11EdgeS001G016082P04LogH0 = N3.frac (26423005759048878766884803164659524650442979639973777645663879343974874183442288422959053644829312189201530972232683073354196) (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055) := rfl
  have hBridge8 : q11EdgeS001G016082P04LogP6 = N3.frac (3047833663790311819712619403105177577303311670096569051023107946847786525852271270427475202247001417140064741754531703420248425050497448801) (1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752509126633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752509126632 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852020754409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852020754408 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347002501143 : Int) * 1 < (0 : Int) * 1852020754409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347002501142 rfl
  have hBridge16 : q11EdgeS001G016082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082P04LogY) = N3.frac (347002501143) (1852020754409) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347002501143) (1852020754409))
  have hInt18 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347002501143 : Int) * (26423005759048878766884803164659524650442979639973777645663879343974874183442288422959053644829312189201530972232683073354196 : Int) * (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 : Int) = (-9168849086105854136898812340694096719721176717976326505979508141051455369003213880162384679832081718973308083449521509423546150333846028 : Int) * 1852020754409 * 26110860338534662737288478870050990300049436222256414085143991882776066605160723643948730087128643584656339826555719605022055 := rfl
  have hBridge22 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0) = N3.frac (-9168849086105854136898812340694096719721176717976326505979508141051455369003213880162384679832081718973308083449521509423546150333846028) (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9168849086105854136898812340694096719721176717976326505979508141051455369003213880162384679832081718973308083449521509423546150333846028 : Int) * (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 : Int) = (-18337698172211708273797624681388193439442353435952653011959016282102910738006427760324769359664163437946616166899043018847092300667692056 : Int) * 1 * 48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) = N3.frac (-18337698172211708273797624681388193439442353435952653011959016282102910738006427760324769359664163437946616166899043018847092300667692056) (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3015754885357566817762753105022323087280811319495620322206751076261069401036478913293828648911096198619213956099851672830815706941995578538844874396531885011529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347002501143 : Int) * (3047833663790311819712619403105177577303311670096569051023107946847786525852271270427475202247001417140064741754531703420248425050497448801 : Int) * (3015754885357566817762753105022323087280811319495620322206751076261069401036478913293828648911096198619213956099851672830815706941995578538844874396531885011529 : Int) = (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543 : Int) * 1852020754409 * 1628359119722676681082256566580398132811328356839670180207562605184594111473968893601812937042256658949368870079929895304037386485272771120559651681 := rfl
  have hBridge32 : ((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) = N3.frac (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543) (3015754885357566817762753105022323087280811319495620322206751076261069401036478913293828648911096198619213956099851672830815706941995578538844874396531885011529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852020754409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347002501143 : Int) * (-347002501143 : Int) * (3429980874761681492939281 : Int) = (120410735799497716306449 : Int) * 1852020754409 * 1852020754409 := rfl
  have hBridge37 : (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) = N3.frac (120410735799497716306449) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082P04LogY ^ 2) = (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogY) := pow_two q11EdgeS001G016082P04LogY
  have hBridge39 : (q11EdgeS001G016082P04LogY ^ 2) = N3.frac (120410735799497716306449) (3429980874761681492939281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3429980874761681492939281 - (120410735799497716306449 : Int) * 1) * (3429980874761681492939281 : Int) = (3309570138962183776632832 : Int) * 1 * 3429980874761681492939281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2)) = N3.frac (3309570138962183776632832) (3429980874761681492939281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3015754885357566817762753105022323087280811319495620322206751076261069401036478913293828648911096198619213956099851672830815706941995578538844874396531885011529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3429980874761681492939281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2909885704742364382504342984402556255132794413660133039815903301644095619733253650085243047290868302728160355589024553351417190487833736907575028895671268671488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3309570138962183776632832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543 : Int) * 3429980874761681492939281 * (2909885704742364382504342984402556255132794413660133039815903301644095619733253650085243047290868302728160355589024553351417190487833736907575028895671268671488 : Int) = (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543 : Int) * 3015754885357566817762753105022323087280811319495620322206751076261069401036478913293828648911096198619213956099851672830815706941995578538844874396531885011529 * (3309570138962183776632832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))) = N3.frac (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543) (2909885704742364382504342984402556255132794413660133039815903301644095619733253650085243047290868302728160355589024553351417190487833736907575028895671268671488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2909885704742364382504342984402556255132794413660133039815903301644095619733253650085243047290868302728160355589024553351417190487833736907575028895671268671488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543 : Int) * (1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744 : Int) = (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543 : Int) * 1 * 2909885704742364382504342984402556255132794413660133039815903301644095619733253650085243047290868302728160355589024553351417190487833736907575028895671268671488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2)))) = N3.frac (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543) (1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G016082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G016082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G016082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((376254563317 : Int) * 1099511627776 - (752509126633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G016082P04LogUp - q11EdgeS001G016082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752509126633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752509126633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752509126633 : Int) = (1 : Int) * 1099511627776 * (752509126633 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082P04LogUp - q11EdgeS001G016082P04LogDown) / q11EdgeS001G016082P04LogDown) = N3.frac (1) (752509126633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18337698172211708273797624681388193439442353435952653011959016282102910738006427760324769359664163437946616166899043018847092300667692056 : Int) * 1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744 - (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543 : Int) * 48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495) * (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) = (-2758631745654088012879893613245511737198492327897230083495304178374161565764076364736127368161756960932148518739917201372759358535358851891802049799775221269651 : Int) * 48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 * 1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) = N3.frac (-2758631745654088012879893613245511737198492327897230083495304178374161565764076364736127368161756960932148518739917201372759358535358851891802049799775221269651) (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2758631745654088012879893613245511737198492327897230083495304178374161565764076364736127368161756960932148518739917201372759358535358851891802049799775221269651 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720) * (693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 : Int) = (698686944419403909206112042985853185341139352290587444617716094717770902763412882536286635548137034483868679373771449747672844743090883126807228538637867984229763961798327773 : Int) * 7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) + ((q11EdgeS001G016082P04LogK : Rat) * L2.lo)) = N3.frac (698686944419403909206112042985853185341139352290587444617716094717770902763412882536286635548137034483868679373771449747672844743090883126807228538637867984229763961798327773) (693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18337698172211708273797624681388193439442353435952653011959016282102910738006427760324769359664163437946616166899043018847092300667692056 : Int) * 1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744 + (1057605904403071554932154624357528360017410378660369941048024440645461427184072760565656025966319265419467935341770887241514491122929190810287586479543 : Int) * 48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495) * (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) = (-2758631735078028968849178063923965493623208727723126296891604767893917159309462092895399762505196701268955864545237847955050486120213940662510141696899356474221 : Int) * 48357855262441003216309389611975890931795098142338455010207469406132703167299394935762290603681506792288112542582396034966817806183490495 * 1454942852371182191252171492201278127566397206830066519907951650822047809866626825042621523645434151364080177794512276675708595243916868453787514447835634335744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) = N3.frac (-2758631735078028968849178063923965493623208727723126296891604767893917159309462092895399762505196701268955864545237847955050486120213940662510141696899356474221) (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752509126633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2758631735078028968849178063923965493623208727723126296891604767893917159309462092895399762505196701268955864545237847955050486120213940662510141696899356474221 : Int) * 752509126633 + (1 : Int) * 7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720) * (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) = (-2758631735068361691730021206629141713913482073748201594027571999091845494330878331350573510036149449069491827594063829237728767505848730833378572440118470294381 : Int) * 7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 * 752509126633 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) + ((q11EdgeS001G016082P04LogUp - q11EdgeS001G016082P04LogDown) / q11EdgeS001G016082P04LogDown)) = N3.frac (-2758631735068361691730021206629141713913482073748201594027571999091845494330878331350573510036149449069491827594063829237728767505848730833378572440118470294381) (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2758631735068361691730021206629141713913482073748201594027571999091845494330878331350573510036149449069491827594063829237728767505848730833378572440118470294381 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720) * (693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 : Int) = (698686945428937440506124806499426054183982595800933024789625059957354560660625631053683022288275448877587676030409377150996151094509878395169327548351605439579483499960402467 : Int) * 7274714261855910956260857461006390637831986034150332599539758254110239049333134125213107618227170756820400888972561383378542976219584342268937572239178171678720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) + ((q11EdgeS001G016082P04LogUp - q11EdgeS001G016082P04LogDown) / q11EdgeS001G016082P04LogDown)) + ((q11EdgeS001G016082P04LogK : Rat) * L2.hi)) = N3.frac (698686945428937440506124806499426054183982595800933024789625059957354560660625631053683022288275448877587676030409377150996151094509878395169327548351605439579483499960402467) (693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107302877080 : Int) * 693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 ≤ (698686944419403909206112042985853185341139352290587444617716094717770902763412882536286635548137034483868679373771449747672844743090883126807228538637867984229763961798327773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365973424712495861105091682501514906104682877909306654408292165876612937238474139009024087215146686949825625646230530774008797929390981650592138182481911225142049926019022848 rfl
  have hInt115 : (698686944419403909206112042985853185341139352290587444617716094717770902763412882536286635548137034483868679373771449747672844743090883126807228538637867984229763961798327773 : Int) * 1099511627776 < ((1107302877080 : Int)+1) * 693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327797390360127482959702615766459054565024042156604886532923182759083383231681016670021362826354430453243001613268197346656082462643963100092368447383560774857950073980977151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) + ((q11EdgeS001G016082P04LogK : Rat) * L2.lo))) = N3.frac (1107302877080) 1099511627776 := root129_rdn_cert (1107302877080 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107302878681 : Int)-1) * 693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 < (698686945428937440506124806499426054183982595800933024789625059957354560660625631053683022288275448877587676030409377150996151094509878395169327548351605439579483499960402467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326525602645624377818860544727906034637227923553577428326163871855206600731656890606714346398961006313491325135190976157219145596732816109810635717996959974795748035256123391 rfl
  have hInt119 : (698686945428937440506124806499426054183982595800933024789625059957354560660625631053683022288275448877587676030409377150996151094509878395169327548351605439579483499960402467 : Int) * 1099511627776 ≤ (1107302878681 : Int) * 693770815072623344064794298267973960669706920065911540941215348635696320470155155679045450041501117403068627259498728120664880392034944750684506629865472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367245212426998966245933753540067926032478996512334112615051476780489719738498265072331103642540111089577302124307751963445734795302128640873870911868512025204251964743876608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) + ((q11EdgeS001G016082P04LogUp - q11EdgeS001G016082P04LogDown) / q11EdgeS001G016082P04LogDown)) + ((q11EdgeS001G016082P04LogK : Rat) * L2.hi))) = N3.frac (1107302878681) 1099511627776 := root129_rup_cert (1107302878681 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082P04LogPositive.lo = N3.frac (138412859635) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G016082P04LogPositive.hi = N3.frac (1107302878681) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107302877080 : Int) * 137438953472 = (138412859635 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) + ((q11EdgeS001G016082P04LogK : Rat) * L2.lo))) = q11EdgeS001G016082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107302878681 : Int) * 1099511627776 = (1107302878681 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082P04LogY * q11EdgeS001G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P04LogY) * q11EdgeS001G016082P04LogP6) / ((1 : Rat) - (q11EdgeS001G016082P04LogY ^ 2))))) + ((q11EdgeS001G016082P04LogUp - q11EdgeS001G016082P04LogDown) / q11EdgeS001G016082P04LogDown)) + ((q11EdgeS001G016082P04LogK : Rat) * L2.hi))) = q11EdgeS001G016082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082P04LogValue : QI := ⟨((138412859635 : Rat) / 137438953472), ((1107302878681 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P04LogValue_exact : logI q11EdgeS001G016082P04LogArgument = q11EdgeS001G016082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P04LogArgument q11EdgeS001G016082P04LogK q11EdgeS001G016082P04LogPositive q11EdgeS001G016082P04LogValue q11EdgeS001G016082P04LogK_exact q11EdgeS001G016082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P04LogArgument = N3.frac (16771953400497364146843688917301610609561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (16771953400497364146843688917301610609561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16771953400497364146843688917301610609560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P04LogPositive.lo = N3.frac (138412859635) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G016082P04LogPositive.hi = N3.frac (1107302878681) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082P04LogValue.lo = N3.frac (138412859635) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G016082P04LogValue.hi = N3.frac (1107302878681) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138412859635 : Int) * 137438953472 = (138412859635 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G016082P04LogPositive.lo = q11EdgeS001G016082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107302878681 : Int) * 1099511627776 = (1107302878681 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082P04LogPositive.hi = q11EdgeS001G016082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P04AtanMagnitude : Rat := ((129274013991297750331 : Rat) / 7757751418750000000)
def q11EdgeS001G016082P04AtanReduced : Rat := ((7757751418750000000 : Rat) / 129274013991297750331)
def q11EdgeS001G016082P04AtanRatio : Rat := ((7757751418750000000 : Rat) / 129274013991297750331)
def q11EdgeS001G016082P04AtanDown : Rat := ((65981844509 : Rat) / 1099511627776)
def q11EdgeS001G016082P04AtanUp : Rat := ((32990922255 : Rat) / 549755813888)
def q11EdgeS001G016082P04AtanIndex : Nat := 0
theorem q11EdgeS001G016082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P04AtanArgument = q11EdgeS001G016082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P04AtanArgument = N3.frac (129274013991297750331) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (129274013991297750331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129274013991297750331 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P04AtanMagnitude = N3.frac (129274013991297750331) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129274013991297750331 : Int) * 7757751418750000000 = (129274013991297750331 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082P04AtanArgument = q11EdgeS001G016082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P04AtanMagnitude = q11EdgeS001G016082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P04AtanMagnitude = N3.frac (129274013991297750331) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (129274013991297750331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121516262572547750330 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (129274013991297750331 : Int) = (7757751418750000000 : Int) * 1 * (129274013991297750331 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P04AtanMagnitude) = N3.frac (7757751418750000000) (129274013991297750331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P04AtanReduced = N3.frac (7757751418750000000) (129274013991297750331) := rfl
  have hInt14 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 129274013991297750331 = (7757751418750000000 : Int) * 129274013991297750331 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P04AtanMagnitude) = q11EdgeS001G016082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P04AtanIndex_exact : atIdx q11EdgeS001G016082P04AtanReduced = q11EdgeS001G016082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P04AtanReduced = N3.frac (7757751418750000000) (129274013991297750331) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129274013991297750331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129274013991297750330 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7757751418750000000 : Int) * 8 < (1 : Int) * 129274013991297750331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67212002641297750330 rfl
  have hBridge13 : q11EdgeS001G016082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P04AtanIndex]
theorem q11EdgeS001G016082P04AtanRatio_exact : (q11EdgeS001G016082P04AtanReduced - (q11EdgeS001G016082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P04AtanReduced * ((q11EdgeS001G016082P04AtanIndex : Rat) / 4)) = q11EdgeS001G016082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P04AtanReduced = N3.frac (7757751418750000000) (129274013991297750331) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 1 - (0 : Int) * 129274013991297750331) * (129274013991297750331 : Int) = (7757751418750000000 : Int) * 129274013991297750331 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P04AtanReduced - ((q11EdgeS001G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (7757751418750000000) (129274013991297750331) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129274013991297750331 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P04AtanReduced * ((q11EdgeS001G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P04AtanReduced * ((q11EdgeS001G016082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7757751418750000000 : Int) * 1 * (129274013991297750331 : Int) = (7757751418750000000 : Int) * 129274013991297750331 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P04AtanReduced - ((q11EdgeS001G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P04AtanReduced * ((q11EdgeS001G016082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7757751418750000000) (129274013991297750331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P04AtanRatio = N3.frac (7757751418750000000) (129274013991297750331) := rfl
  have hInt35 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129274013991297750331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7757751418750000000 : Int) * 129274013991297750331 = (7757751418750000000 : Int) * 129274013991297750331 := rfl
  have hBridge38 : ((q11EdgeS001G016082P04AtanReduced - ((q11EdgeS001G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P04AtanReduced * ((q11EdgeS001G016082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P04AtanDown_exact : rdn q11EdgeS001G016082P04AtanRatio = q11EdgeS001G016082P04AtanDown := by
  have hBridge1 : q11EdgeS001G016082P04AtanRatio = N3.frac (7757751418750000000) (129274013991297750331) := rfl
  have hInt2 : 0 < (129274013991297750331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65981844509 : Int) * 129274013991297750331 ≤ (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83287265738454717521 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 < ((65981844509 : Int)+1) * 129274013991297750331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45986748252843032809 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P04AtanRatio) = N3.frac (65981844509) 1099511627776 := root129_rdn_cert (65981844509 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65981844509 : Int) * 1099511627776 = (65981844509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P04AtanRatio) = q11EdgeS001G016082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P04AtanUp_exact : rup q11EdgeS001G016082P04AtanRatio = q11EdgeS001G016082P04AtanUp := by
  have hBridge1 : q11EdgeS001G016082P04AtanRatio = N3.frac (7757751418750000000) (129274013991297750331) := rfl
  have hInt2 : 0 < (129274013991297750331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65981844510 : Int)-1) * 129274013991297750331 < (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83287265738454717520 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 ≤ (65981844510 : Int) * 129274013991297750331 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45986748252843032810 rfl
  have hBridge5 : (rup q11EdgeS001G016082P04AtanRatio) = N3.frac (65981844510) 1099511627776 := root129_rup_cert (65981844510 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P04AtanUp = N3.frac (32990922255) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65981844510 : Int) * 549755813888 = (32990922255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P04AtanRatio) = q11EdgeS001G016082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P04AtanH0 : Rat := ((1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G016082P04AtanH1 : Rat := ((351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G016082P04AtanH2 : Rat := ((174469175167038782787735371789596933612783428961250468921703860501568009499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G016082P04AtanH3 : Rat := ((144284591017626463706130492943458357623596033702255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G016082P04AtanH4 : Rat := ((13259001581517632240708207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G016082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P04AtanP1 : Rat := ((4353603804809853451081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G016082P04AtanP2 : Rat := ((18953866089254832547273401636475805660068561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G016082P04AtanP3 : Rat := ((82517623522036296366902654502647019067777342294772441280919564441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G016082P04AtanP4 : Rat := ((359249039729404279873342573005701607218484463281148081776497733925284871023715220610721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G016082P04AtanP5 : Rat := ((1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G016082P04AtanP6 : Rat := ((6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G016082P04AtanH6_exact : hsum (-q11EdgeS001G016082P04AtanDown ^ 2) 6 0 = q11EdgeS001G016082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge8 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (-4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P04AtanH5_exact : hsum (-q11EdgeS001G016082P04AtanDown ^ 2) 5 1 = q11EdgeS001G016082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge8 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (-4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4353603804809853451081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH6)) = q11EdgeS001G016082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P04AtanDown ^ 2) 5 0 q11EdgeS001G016082P04AtanH6 q11EdgeS001G016082P04AtanH5 q11EdgeS001G016082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_559f64c68f50b53d : q11EdgeS001G016082P04AtanH4 = N3.frac (13259001581517632240708207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanH4_exact : hsum (-q11EdgeS001G016082P04AtanDown ^ 2) 4 2 = q11EdgeS001G016082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge8 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (-4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P04AtanH4 = N3.frac (13259001581517632240708207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_559f64c68f50b53d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4353603804809853451081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4353603804809853451081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH5) = N3.frac (-4353603804809853451081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4353603804809853451081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259001581517632240708207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH5)) = N3.frac (13259001581517632240708207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259001581517632240708207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259001581517632240708207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH5)) = q11EdgeS001G016082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P04AtanDown ^ 2) 4 1 q11EdgeS001G016082P04AtanH5 q11EdgeS001G016082P04AtanH4 q11EdgeS001G016082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bdab0a4ae44c874b : q11EdgeS001G016082P04AtanH3 = N3.frac (144284591017626463706130492943458357623596033702255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanH3_exact : hsum (-q11EdgeS001G016082P04AtanDown ^ 2) 3 3 = q11EdgeS001G016082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge8 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (-4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P04AtanH3 = N3.frac (144284591017626463706130492943458357623596033702255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bdab0a4ae44c874b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P04AtanH4 = N3.frac (13259001581517632240708207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_559f64c68f50b53d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4353603804809853451081 : Int) * (13259001581517632240708207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-57724439733275028004900785064808760334469721767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH4) = N3.frac (-57724439733275028004900785064808760334469721767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-57724439733275028004900785064808760334469721767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144284591017626463706130492943458357623596033702255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH4)) = N3.frac (144284591017626463706130492943458357623596033702255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144284591017626463706130492943458357623596033702255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144284591017626463706130492943458357623596033702255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH4)) = q11EdgeS001G016082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P04AtanDown ^ 2) 3 2 q11EdgeS001G016082P04AtanH4 q11EdgeS001G016082P04AtanH3 q11EdgeS001G016082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5aed58c2eb27c0ad : q11EdgeS001G016082P04AtanH2 = N3.frac (174469175167038782787735371789596933612783428961250468921703860501568009499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanH2_exact : hsum (-q11EdgeS001G016082P04AtanDown ^ 2) 2 4 = q11EdgeS001G016082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge8 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (-4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P04AtanH2 = N3.frac (174469175167038782787735371789596933612783428961250468921703860501568009499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5aed58c2eb27c0ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P04AtanH3 = N3.frac (144284591017626463706130492943458357623596033702255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bdab0a4ae44c874b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4353603804809853451081 : Int) * (144284591017626463706130492943458357623596033702255 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-89736849204253168202216156790399890827495365887161586467030685280269665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH3) = N3.frac (-89736849204253168202216156790399890827495365887161586467030685280269665) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-89736849204253168202216156790399890827495365887161586467030685280269665 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174469175167038782787735371789596933612783428961250468921703860501568009499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH3)) = N3.frac (174469175167038782787735371789596933612783428961250468921703860501568009499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174469175167038782787735371789596933612783428961250468921703860501568009499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174469175167038782787735371789596933612783428961250468921703860501568009499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH3)) = q11EdgeS001G016082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P04AtanDown ^ 2) 2 3 q11EdgeS001G016082P04AtanH3 q11EdgeS001G016082P04AtanH2 q11EdgeS001G016082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a8f66183692a991d : q11EdgeS001G016082P04AtanH1 = N3.frac (351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanH1_exact : hsum (-q11EdgeS001G016082P04AtanDown ^ 2) 1 5 = q11EdgeS001G016082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge8 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (-4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P04AtanH1 = N3.frac (351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8f66183692a991d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P04AtanH2 = N3.frac (174469175167038782787735371789596933612783428961250468921703860501568009499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5aed58c2eb27c0ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4353603804809853451081 : Int) * (174469175167038782787735371789596933612783428961250468921703860501568009499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-759569664829256843776496302048560530527729087054151719376831200518583242329429990300592939818419 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH2) = N3.frac (-759569664829256843776496302048560530527729087054151719376831200518583242329429990300592939818419) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-759569664829256843776496302048560530527729087054151719376831200518583242329429990300592939818419 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH2)) = N3.frac (351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH2)) = q11EdgeS001G016082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P04AtanDown ^ 2) 1 4 q11EdgeS001G016082P04AtanH2 q11EdgeS001G016082P04AtanH1 q11EdgeS001G016082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2ff48e28ac2644b : q11EdgeS001G016082P04AtanH0 = N3.frac (1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanH0_exact : hsum (-q11EdgeS001G016082P04AtanDown ^ 2) 0 6 = q11EdgeS001G016082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge8 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (-4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P04AtanH0 = N3.frac (1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2ff48e28ac2644b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P04AtanH1 = N3.frac (351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8f66183692a991d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4353603804809853451081 : Int) * (351678291262120906751402085215927538378918517101793555321885034090147671511476260763488151404716621 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1531067946907797418589731104033698263722394215484999715003425557817769870278336903150103357540818576062189077457691117301 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH1) = N3.frac (-1531067946907797418589731104033698263722394215484999715003425557817769870278336903150103357540818576062189077457691117301) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1531067946907797418589731104033698263722394215484999715003425557817769870278336903150103357540818576062189077457691117301 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH1)) = N3.frac (1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P04AtanDown ^ 2)) * q11EdgeS001G016082P04AtanH1)) = q11EdgeS001G016082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P04AtanDown ^ 2) 0 5 q11EdgeS001G016082P04AtanH1 q11EdgeS001G016082P04AtanH0 q11EdgeS001G016082P04AtanH1_exact hBridge33
theorem q11EdgeS001G016082P04AtanP0_exact : (q11EdgeS001G016082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6d8392935a0c07d : q11EdgeS001G016082P04AtanP1 = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanP1_exact : (q11EdgeS001G016082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P04AtanP1 = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6d8392935a0c07d
  have hBridge2 : q11EdgeS001G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge10 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4353603804809853451081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P04AtanP0 * (q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4353603804809853451081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4353603804809853451081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P04AtanP0 * (q11EdgeS001G016082P04AtanDown ^ 2)) = q11EdgeS001G016082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04AtanDown ^ 2) 0 q11EdgeS001G016082P04AtanP0 q11EdgeS001G016082P04AtanP1 q11EdgeS001G016082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0cda1956b91969f : q11EdgeS001G016082P04AtanP2 = N3.frac (18953866089254832547273401636475805660068561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanP2_exact : (q11EdgeS001G016082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P04AtanP2 = N3.frac (18953866089254832547273401636475805660068561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0cda1956b91969f
  have hBridge2 : q11EdgeS001G016082P04AtanP1 = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6d8392935a0c07d
  have hBridge3 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge10 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4353603804809853451081 : Int) * (4353603804809853451081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18953866089254832547273401636475805660068561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P04AtanP1 * (q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (18953866089254832547273401636475805660068561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18953866089254832547273401636475805660068561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18953866089254832547273401636475805660068561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P04AtanP1 * (q11EdgeS001G016082P04AtanDown ^ 2)) = q11EdgeS001G016082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04AtanDown ^ 2) 1 q11EdgeS001G016082P04AtanP1 q11EdgeS001G016082P04AtanP2 q11EdgeS001G016082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6264ecd7545816d7 : q11EdgeS001G016082P04AtanP3 = N3.frac (82517623522036296366902654502647019067777342294772441280919564441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanP3_exact : (q11EdgeS001G016082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P04AtanP3 = N3.frac (82517623522036296366902654502647019067777342294772441280919564441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6264ecd7545816d7
  have hBridge2 : q11EdgeS001G016082P04AtanP2 = N3.frac (18953866089254832547273401636475805660068561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0cda1956b91969f
  have hBridge3 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge10 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18953866089254832547273401636475805660068561 : Int) * (4353603804809853451081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (82517623522036296366902654502647019067777342294772441280919564441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P04AtanP2 * (q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (82517623522036296366902654502647019067777342294772441280919564441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82517623522036296366902654502647019067777342294772441280919564441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (82517623522036296366902654502647019067777342294772441280919564441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P04AtanP2 * (q11EdgeS001G016082P04AtanDown ^ 2)) = q11EdgeS001G016082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04AtanDown ^ 2) 2 q11EdgeS001G016082P04AtanP2 q11EdgeS001G016082P04AtanP3 q11EdgeS001G016082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_376e603beca2f538 : q11EdgeS001G016082P04AtanP4 = N3.frac (359249039729404279873342573005701607218484463281148081776497733925284871023715220610721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanP4_exact : (q11EdgeS001G016082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P04AtanP4 = N3.frac (359249039729404279873342573005701607218484463281148081776497733925284871023715220610721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_376e603beca2f538
  have hBridge2 : q11EdgeS001G016082P04AtanP3 = N3.frac (82517623522036296366902654502647019067777342294772441280919564441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6264ecd7545816d7
  have hBridge3 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge10 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82517623522036296366902654502647019067777342294772441280919564441 : Int) * (4353603804809853451081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (359249039729404279873342573005701607218484463281148081776497733925284871023715220610721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P04AtanP3 * (q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (359249039729404279873342573005701607218484463281148081776497733925284871023715220610721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359249039729404279873342573005701607218484463281148081776497733925284871023715220610721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (359249039729404279873342573005701607218484463281148081776497733925284871023715220610721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P04AtanP3 * (q11EdgeS001G016082P04AtanDown ^ 2)) = q11EdgeS001G016082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04AtanDown ^ 2) 3 q11EdgeS001G016082P04AtanP3 q11EdgeS001G016082P04AtanP4 q11EdgeS001G016082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7b1903eb82f1a9a7 : q11EdgeS001G016082P04AtanP5 = N3.frac (1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanP5_exact : (q11EdgeS001G016082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P04AtanP5 = N3.frac (1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b1903eb82f1a9a7
  have hBridge2 : q11EdgeS001G016082P04AtanP4 = N3.frac (359249039729404279873342573005701607218484463281148081776497733925284871023715220610721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_376e603beca2f538
  have hBridge3 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge10 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (359249039729404279873342573005701607218484463281148081776497733925284871023715220610721 : Int) * (4353603804809853451081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P04AtanP4 * (q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P04AtanP4 * (q11EdgeS001G016082P04AtanDown ^ 2)) = q11EdgeS001G016082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04AtanDown ^ 2) 4 q11EdgeS001G016082P04AtanP4 q11EdgeS001G016082P04AtanP5 q11EdgeS001G016082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7cf50aeed383355b : q11EdgeS001G016082P04AtanP6 = N3.frac (6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanP6_exact : (q11EdgeS001G016082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P04AtanP6 = N3.frac (6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7cf50aeed383355b
  have hBridge2 : q11EdgeS001G016082P04AtanP5 = N3.frac (1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b1903eb82f1a9a7
  have hBridge3 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65981844509 : Int) * (65981844509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4353603804809853451081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P04AtanDown ^ 2) = (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanDown) := pow_two q11EdgeS001G016082P04AtanDown
  have hBridge10 : (q11EdgeS001G016082P04AtanDown ^ 2) = N3.frac (4353603804809853451081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1564027986240220678132858198480448303198935456151302594072281411008999961409464004068127897588423662317639401 : Int) * (4353603804809853451081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P04AtanP5 * (q11EdgeS001G016082P04AtanDown ^ 2)) = N3.frac (6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P04AtanP5 * (q11EdgeS001G016082P04AtanDown ^ 2)) = q11EdgeS001G016082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P04AtanDown ^ 2) 5 q11EdgeS001G016082P04AtanP5 q11EdgeS001G016082P04AtanP6 q11EdgeS001G016082P04AtanP5_exact hBridge19
def q11EdgeS001G016082P04AtanSeries : QI := ⟨((1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Rat) / (6435 * 2 ^ 520)), ((1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G016082P04AtanShifted : QI := ⟨((1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Rat) / (6435 * 2 ^ 520)), ((1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G016082P04AtanPositive : QI := ⟨((636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401 : Rat) / (122737884521484375 * 2 ^ 520)), ((636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G016082P04AtanValue : QI := ⟨((1661206015939 : Rat) / 1099511627776), ((1661206015941 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_989f796f90fbc931 : q11EdgeS001G016082P04AtanSeries.lo = N3.frac (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_991d8536a72d0b37 : q11EdgeS001G016082P04AtanSeries.hi = N3.frac (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanSeries_exact : atser q11EdgeS001G016082P04AtanRatio = q11EdgeS001G016082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P04AtanRatio q11EdgeS001G016082P04AtanDown q11EdgeS001G016082P04AtanUp q11EdgeS001G016082P04AtanH0 q11EdgeS001G016082P04AtanP6 q11EdgeS001G016082P04AtanSeries
    q11EdgeS001G016082P04AtanDown_exact q11EdgeS001G016082P04AtanUp_exact q11EdgeS001G016082P04AtanH0_exact q11EdgeS001G016082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P04AtanDown = N3.frac (65981844509) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082P04AtanUp = N3.frac (32990922255) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082P04AtanH0 = N3.frac (1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2ff48e28ac2644b
  have hBridge7 : q11EdgeS001G016082P04AtanP6 = N3.frac (6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7cf50aeed383355b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65981844509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65981844509 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (65981844509 : Int) * (1276682621706111954461090259037457179529481973234980639136172955929802803028058054438524346516127407984709881049052318103819 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (84237874232755147274197746362424031626459977339308992251108404055491158068429680912187770731237954494480332420854455854932190977079871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanH0) = N3.frac (84237874232755147274197746362424031626459977339308992251108404055491158068429680912187770731237954494480332420854455854932190977079871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65981844509 : Int) * (6809158191724517864362580568369980075894026299100454704357657557830214464496738494810123334728501683930564192776542647721151642481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (449280817043550748289364543460172868951067662429202928874124525704221886218546500302196261351168557839651150520424937964544190864591300986829 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanP6) = N3.frac (449280817043550748289364543460172868951067662429202928874124525704221886218546500302196261351168557839651150520424937964544190864591300986829) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (449280817043550748289364543460172868951067662429202928874124525704221886218546500302196261351168557839651150520424937964544190864591300986829 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (449280817043550748289364543460172868951067662429202928874124525704221886218546500302196261351168557839651150520424937964544190864591300986829 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanP6) / (13 : Rat)) = N3.frac (449280817043550748289364543460172868951067662429202928874124525704221886218546500302196261351168557839651150520424937964544190864591300986829) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((84237874232755147274197746362424031626459977339308992251108404055491158068429680912187770731237954494480332420854455854932190977079871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (449280817043550748289364543460172868951067662429202928874124525704221886218546500302196261351168557839651150520424937964544190864591300986829 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanH0) - ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanP6) / (13 : Rat))) = N3.frac (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((84237874232755147274197746362424031626459977339308992251108404055491158068429680912187770731237954494480332420854455854932190977079871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (449280817043550748289364543460172868951067662429202928874124525704221886218546500302196261351168557839651150520424937964544190864591300986829 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1323885434942558608520883386555063011738076119179140097206107015596083535441438370991119785601664746130500662874826029408423073225498088644386851195123805263203 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanH0) + ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanP6) / (13 : Rat))) = N3.frac (1323885434942558608520883386555063011738076119179140097206107015596083535441438370991119785601664746130500662874826029408423073225498088644386851195123805263203) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32990922255 : Int) * 1099511627776 - (65981844509 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G016082P04AtanUp - q11EdgeS001G016082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1323885434942558608520883386555063011738076119179140097206107015596083535441438370991119785601664746130500662874826029408423073225498088644386851195123805263203 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanH0) + ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P04AtanUp - q11EdgeS001G016082P04AtanDown)) = N3.frac (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P04AtanSeries.lo = N3.frac (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_989f796f90fbc931
  have hBridge52 : q11EdgeS001G016082P04AtanSeries.hi = N3.frac (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_991d8536a72d0b37
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanH0) - ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanP6) / (13 : Rat))) = q11EdgeS001G016082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanH0) + ((q11EdgeS001G016082P04AtanDown * q11EdgeS001G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P04AtanUp - q11EdgeS001G016082P04AtanDown)) = q11EdgeS001G016082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_475acdb17e9321c0 : q11EdgeS001G016082P04AtanShifted.lo = N3.frac (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a8f512ee9a7ad0c : q11EdgeS001G016082P04AtanShifted.hi = N3.frac (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanShifted_exact : atanS q11EdgeS001G016082P04AtanReduced = q11EdgeS001G016082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P04AtanReduced q11EdgeS001G016082P04AtanRatio q11EdgeS001G016082P04AtanIndex q11EdgeS001G016082P04AtanSeries q11EdgeS001G016082P04AtanShifted
    q11EdgeS001G016082P04AtanIndex_exact q11EdgeS001G016082P04AtanRatio_exact q11EdgeS001G016082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P04AtanSeries.lo = N3.frac (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_989f796f90fbc931
  have hBridge5 : q11EdgeS001G016082P04AtanSeries.hi = N3.frac (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_991d8536a72d0b37
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P04AtanSeries.lo) = N3.frac (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P04AtanSeries.hi) = N3.frac (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P04AtanShifted.lo = N3.frac (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_475acdb17e9321c0
  have hBridge17 : q11EdgeS001G016082P04AtanShifted.hi = N3.frac (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a8f512ee9a7ad0c
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P04AtanSeries.lo) = q11EdgeS001G016082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P04AtanSeries.hi) = q11EdgeS001G016082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0ae75174538be88b : q11EdgeS001G016082P04AtanPositive.lo = N3.frac (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64991aa36277b878 : q11EdgeS001G016082P04AtanPositive.hi = N3.frac (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P04AtanPositive_exact : atanP q11EdgeS001G016082P04AtanMagnitude = q11EdgeS001G016082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P04AtanMagnitude q11EdgeS001G016082P04AtanReduced q11EdgeS001G016082P04AtanShifted q11EdgeS001G016082P04AtanPositive
    q11EdgeS001G016082P04AtanReduced_exact q11EdgeS001G016082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P04AtanMagnitude = N3.frac (129274013991297750331) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (129274013991297750331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121516262572547750330 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P04AtanShifted.lo = N3.frac (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_475acdb17e9321c0
  have hBridge24 : q11EdgeS001G016082P04AtanShifted.hi = N3.frac (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a8f512ee9a7ad0c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1323885434962647060442166796564003589911795144356632326254156104951862210476627638130424977367138915903714233709239515710189324843830296367883071311069782545763 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P04AtanShifted.hi) = N3.frac (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1323885434942558163732874513439822205267178093607999835649121210685183950058157923811452429240629446956201925217953768153784058004809503745637895249735828302493 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P04AtanShifted.lo) = N3.frac (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P04AtanPositive.lo = N3.frac (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ae75174538be88b
  have hBridge46 : q11EdgeS001G016082P04AtanPositive.hi = N3.frac (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64991aa36277b878
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P04AtanShifted.hi) = q11EdgeS001G016082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P04AtanShifted.lo) = q11EdgeS001G016082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P04AtanValue_exact : atanI q11EdgeS001G016082P04AtanArgument = q11EdgeS001G016082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P04AtanArgument q11EdgeS001G016082P04AtanMagnitude q11EdgeS001G016082P04AtanPositive q11EdgeS001G016082P04AtanValue
    q11EdgeS001G016082P04AtanMagnitude_exact q11EdgeS001G016082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P04AtanArgument = N3.frac (129274013991297750331) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (129274013991297750331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129274013991297750331 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P04AtanPositive.lo = N3.frac (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ae75174538be88b
  have hBridge10 : q11EdgeS001G016082P04AtanPositive.hi = N3.frac (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64991aa36277b878
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1661206015939 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 365101582682612867435236448164279853586329701337576802621781964567911802907340137313126777273506139767899400620433226626260895773594526313231055779318784868587535535676850176 rfl
  have hInt13 : (636502402926536044707538571884639890927859179394635914229960576943173072208206677393080142050017216228482210320092804645188685347399652595958194593388674487745141797557687401 : Int) * 1099511627776 < ((1661206015939 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56183788553620591235461065817432157303952129988165635784717634506060616689941477900350083608837725257419715626783754512625365143860923772732325721433906331412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P04AtanPositive.lo) = N3.frac (1661206015939) 1099511627776 := root129_rdn_cert (1661206015939 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1661206015941 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 365110912879277531579808823755712438568752580331255826528637520145354335325251681115387730253537747720032178228099711901372524558833846266422387850289347683696921888300204031 rfl
  have hInt17 : (636502402926919210006376800405634698522814402093874775390007286664885827148089015825747301589991796243398324873743220022035046912961543024995620131323538450883813380354419607 : Int) * 1099511627776 ≤ (1661206015941 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56174458356955927090888690225999572321529250994486611877862078928618084272029934098089130628806117305286938019117269237513736358621603819540993650463343516303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G016082P04AtanPositive.hi) = N3.frac (1661206015941) 1099511627776 := root129_rup_cert (1661206015941 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P04AtanValue.lo = N3.frac (1661206015939) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082P04AtanValue.hi = N3.frac (1661206015941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661206015939 : Int) * 1099511627776 = (1661206015939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P04AtanPositive.lo) = q11EdgeS001G016082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661206015941 : Int) * 1099511627776 = (1661206015941 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P04AtanPositive.hi) = q11EdgeS001G016082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P04 : EV := ⟨⟨((-736896857919 : Rat) / 1099511627776), ((-184224214149 : Rat) / 274877906944)⟩, ⟨((138412859635 : Rat) / 274877906944), ((1107302878681 : Rat) / 2199023255552)⟩, ⟨((1661206015939 : Rat) / 1099511627776), ((1661206015941 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082P04AtU_exact : edge q11EdgeS001G016082P04U q11EdgeS001G016082Y = q11EdgeS001G016082P04 := by
  refine q11Edge082_exact q11EdgeS001G016082P04U q11EdgeS001G016082Y q11EdgeS001G016082P04LogArgument q11EdgeS001G016082P04AtanArgument q11EdgeS001G016082P04LogValue q11EdgeS001G016082P04AtanValue q11EdgeS001G016082P04
    q11EdgeS001G016082P04LogArgument_exact q11EdgeS001G016082P04AtanArgument_exact q11EdgeS001G016082P04LogValue_exact q11EdgeS001G016082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P04U = N3.frac (129274013991297750331) (78271896254945845000) := rfl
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
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (129274013991297750331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129274013991297750331 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P04LogValue.lo = N3.frac (138412859635) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G016082P04LogValue.hi = N3.frac (1107302878681) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (138412859635 : Int) * (274877906944 : Int) = (138412859635 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.lo) = N3.frac (138412859635) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1107302878681 : Int) * (2199023255552 : Int) = (1107302878681 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.hi) = N3.frac (1107302878681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P04AtanValue.lo = N3.frac (1661206015939) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082P04AtanValue.hi = N3.frac (1661206015941) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((138412859635 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136465047309 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.lo) - (1 : Rat)) = N3.frac (-136465047309) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129274013991297750331 : Int) * (-136465047309 : Int) * (21515215015097426081669447680000 : Int) = (-17641384435146775413225185409279 : Int) * 78271896254945845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.lo) - (1 : Rat))) = N3.frac (-17641384435146775413225185409279) (21515215015097426081669447680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1661206015939 : Int) * (1075760750754871304083472384 : Int) = (161090291587335154543203125 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P04AtanValue.lo) = N3.frac (161090291587335154543203125) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17641384435146775413225185409279 : Int) * 1075760750754871304083472384 + (161090291587335154543203125 : Int) * 21515215015097426081669447680000) * (21515215015097426081669447680000 : Int) = (-14419578603400072322361122909279 : Int) * 21515215015097426081669447680000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P04AtanValue.lo)) = N3.frac (-14419578603400072322361122909279) (21515215015097426081669447680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1107302878681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091720376871 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1091720376871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129274013991297750331 : Int) * (-1091720376871 : Int) * (172121720120779408653355581440000 : Int) = (-141131075274206506905733784994301 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.hi) - (1 : Rat))) = N3.frac (-141131075274206506905733784994301) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1661206015941 : Int) * (1075760750754871304083472384 : Int) = (161090291587529098328671875 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P04AtanValue.hi) = N3.frac (161090291587529098328671875) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-141131075274206506905733784994301 : Int) * 1075760750754871304083472384 + (161090291587529098328671875 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (-115356628620201851173146284994301 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P04AtanValue.hi)) = N3.frac (-115356628620201851173146284994301) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21515215015097426081669447680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-736896857919 : Int) * 21515215015097426081669447680000 ≤ (-14419578603400072322361122909279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8589179931173023691606113386496 rfl
  have hInt80 : (-14419578603400072322361122909279 : Int) * 1099511627776 < ((-736896857919 : Int)+1) * 21515215015097426081669447680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12926035083924402390063334293503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P04AtanValue.lo))) = N3.frac (-736896857919) 1099511627776 := root129_rdn_cert (-736896857919 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-736896856596 : Int)-1) * 172121720120779408653355581440000 < (-115356628620201851173146284994301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121307157227661745790139366375423 rfl
  have hInt84 : (-115356628620201851173146284994301 : Int) * 1099511627776 ≤ (-736896856596 : Int) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50814562893117662863216215064576 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P04AtanValue.hi))) = N3.frac (-736896856596) 1099511627776 := root129_rup_cert (-736896856596 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P04.g.lo = N3.frac (-736896857919) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-736896857919 : Int) * 1099511627776 = (-736896857919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P04AtanValue.lo))) = q11EdgeS001G016082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P04.g.hi = N3.frac (-184224214149) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-736896856596 : Int) * 274877906944 = (-184224214149 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P04AtanValue.hi))) = q11EdgeS001G016082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P04.l.lo = N3.frac (138412859635) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (138412859635 : Int) * 274877906944 = (138412859635 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.lo) = q11EdgeS001G016082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P04.l.hi = N3.frac (1107302878681) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1107302878681 : Int) * 2199023255552 = (1107302878681 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P04LogValue.hi) = q11EdgeS001G016082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P04.a.lo = N3.frac (1661206015939) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1661206015939 : Int) * 1099511627776 = (1661206015939 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082P04AtanValue.lo = q11EdgeS001G016082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P04.a.hi = N3.frac (1661206015941) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1661206015941 : Int) * 1099511627776 = (1661206015941 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082P04AtanValue.hi = q11EdgeS001G016082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P04_exact : edge (q11EdgeS001G016082X - pinnedEdge 4) q11EdgeS001G016082Y = q11EdgeS001G016082P04 := by
  rw [q11EdgeS001G016082P04U_exact]
  exact q11EdgeS001G016082P04AtU_exact

end Li2Lean.P0.Q11Data
end
