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
def q11EdgeS001G016082P00U : Rat := ((168409962118770672831 : Rat) / 78271896254945845000)
def q11EdgeS001G016082P00LogArgument : Rat := ((28422098047920890648324320068728441554561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082P00AtanArgument : Rat := ((168409962118770672831 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082P00U_exact : q11EdgeS001G016082X - pinnedEdge 0 = q11EdgeS001G016082P00U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (8 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (168409962118770672831 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 0) = N3.frac (168409962118770672831) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P00U = N3.frac (168409962118770672831) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168409962118770672831 : Int) * 78271896254945845000 = (168409962118770672831 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 0) = q11EdgeS001G016082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P00LogArgument_exact : q11EdgeS001G016082P00U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P00LogArgument := by
  have hBridge1 : q11EdgeS001G016082P00U = N3.frac (168409962118770672831) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168409962118770672831 : Int) * (168409962118770672831 : Int) * (6126489743345005395941623882764025000000 : Int) = (28361915340845773010472757568728441554561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082P00U * q11EdgeS001G016082P00U) = N3.frac (28361915340845773010472757568728441554561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00U ^ 2) = (q11EdgeS001G016082P00U * q11EdgeS001G016082P00U) := pow_two q11EdgeS001G016082P00U
  have hBridge8 : (q11EdgeS001G016082P00U ^ 2) = N3.frac (28361915340845773010472757568728441554561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28361915340845773010472757568728441554561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (28422098047920890648324320068728441554561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P00U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (28422098047920890648324320068728441554561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P00LogArgument = N3.frac (28422098047920890648324320068728441554561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28422098047920890648324320068728441554561 : Int) * 6126489743345005395941623882764025000000 = (28422098047920890648324320068728441554561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082P00U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P00AtanArgument_exact : q11EdgeS001G016082P00U / q11EdgeS001G016082Y = q11EdgeS001G016082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P00U = N3.frac (168409962118770672831) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168409962118770672831 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (168409962118770672831 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P00U / q11EdgeS001G016082Y) = N3.frac (168409962118770672831) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P00AtanArgument = N3.frac (168409962118770672831) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168409962118770672831 : Int) * 7757751418750000000 = (168409962118770672831 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082P00U / q11EdgeS001G016082Y) = q11EdgeS001G016082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P00LogK : Int := 2
def q11EdgeS001G016082P00LogDown : Rat := ((318804370433 : Rat) / 274877906944)
def q11EdgeS001G016082P00LogUp : Rat := ((1275217481733 : Rat) / 1099511627776)
def q11EdgeS001G016082P00LogY : Rat := ((43926463489 : Rat) / 593682277377)
theorem q11EdgeS001G016082P00LogK_exact : logRed q11EdgeS001G016082P00LogArgument = q11EdgeS001G016082P00LogK := by
  have hBridge1 : q11EdgeS001G016082P00LogArgument = N3.frac (28422098047920890648324320068728441554561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2129282554671779050485760623098975783041 : Int) * 28422098047920890648324320068728441554561 + (-9878197805904781210999629867801501380412 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P00LogArgument.num = (28422098047920890648324320068728441554561 : Int) ∧ q11EdgeS001G016082P00LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (2129282554671779050485760623098975783041) (-9878197805904781210999629867801501380412) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28422098047920890648324320068728441554561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28422098047920890648324320068728441554561 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28422098047920890648324320068728441554561 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24505958973380021583766495531056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28422098047920890648324320068728441554561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (28422098047920890648324320068728441554561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P00LogArgument / pow2z (2 : Int)) = N3.frac (28422098047920890648324320068728441554561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24505958973380021583766495531056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24505958973380021583766495531056099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28422098047920890648324320068728441554561 : Int) * 3 ≤ (4 : Int) * 24505958973380021583766495531056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12757541749757414390093021918039075336317 rfl
  have hBridge42 : (q11EdgeS001G016082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24505958973380021583766495531056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24505958973380021583766495531056099999999 rfl
  have hInt45 : (2 : Int) * 24505958973380021583766495531056100000000 ≤ (28422098047920890648324320068728441554561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36254376197002628777439969144073124663683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G016082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28422098047920890648324320068728441554561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G016082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G016082P00LogDown_exact : rdn (q11EdgeS001G016082P00LogArgument / pow2z q11EdgeS001G016082P00LogK) = q11EdgeS001G016082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogArgument = N3.frac (28422098047920890648324320068728441554561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24505958973380021583766495531056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28422098047920890648324320068728441554561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (28422098047920890648324320068728441554561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P00LogArgument / pow2z q11EdgeS001G016082P00LogK) = N3.frac (28422098047920890648324320068728441554561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24505958973380021583766495531056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275217481732 : Int) * 24505958973380021583766495531056100000000 ≤ (28422098047920890648324320068728441554561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17191380924252402907841127745879827086336 rfl
  have hInt18 : (28422098047920890648324320068728441554561 : Int) * 1099511627776 < ((1275217481732 : Int)+1) * 24505958973380021583766495531056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7314578049127618675925367785176272913663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P00LogArgument / pow2z q11EdgeS001G016082P00LogK)) = N3.frac (1275217481732) 1099511627776 := root129_rdn_cert (1275217481732 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P00LogDown = N3.frac (318804370433) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275217481732 : Int) * 274877906944 = (318804370433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P00LogArgument / pow2z q11EdgeS001G016082P00LogK)) = q11EdgeS001G016082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P00LogUp_exact : rup (q11EdgeS001G016082P00LogArgument / pow2z q11EdgeS001G016082P00LogK) = q11EdgeS001G016082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogArgument = N3.frac (28422098047920890648324320068728441554561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24505958973380021583766495531056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28422098047920890648324320068728441554561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (28422098047920890648324320068728441554561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P00LogArgument / pow2z q11EdgeS001G016082P00LogK) = N3.frac (28422098047920890648324320068728441554561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24505958973380021583766495531056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275217481733 : Int)-1) * 24505958973380021583766495531056100000000 < (28422098047920890648324320068728441554561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17191380924252402907841127745879827086335 rfl
  have hInt18 : (28422098047920890648324320068728441554561 : Int) * 1099511627776 ≤ (1275217481733 : Int) * 24505958973380021583766495531056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7314578049127618675925367785176272913664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P00LogArgument / pow2z q11EdgeS001G016082P00LogK)) = N3.frac (1275217481733) 1099511627776 := root129_rup_cert (1275217481733 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P00LogUp = N3.frac (1275217481733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275217481733 : Int) * 1099511627776 = (1275217481733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P00LogArgument / pow2z q11EdgeS001G016082P00LogK)) = q11EdgeS001G016082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P00LogY_exact : logCoordinate q11EdgeS001G016082P00LogDown = q11EdgeS001G016082P00LogY := by
  have hBridge1 : q11EdgeS001G016082P00LogDown = N3.frac (318804370433) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318804370433 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43926463489 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P00LogDown - (1 : Rat)) = N3.frac (43926463489) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318804370433 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (593682277377 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P00LogDown + (1 : Rat)) = N3.frac (593682277377) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43926463489 : Int) * 274877906944 * (593682277377 : Int) = (43926463489 : Int) * 274877906944 * (593682277377 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P00LogDown - (1 : Rat)) / (q11EdgeS001G016082P00LogDown + (1 : Rat))) = N3.frac (43926463489) (593682277377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P00LogDown = ((q11EdgeS001G016082P00LogDown - (1 : Rat)) / (q11EdgeS001G016082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P00LogDown = N3.frac (43926463489) (593682277377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt23 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43926463489 : Int) * 593682277377 = (43926463489 : Int) * 593682277377 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P00LogDown = q11EdgeS001G016082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P00LogH0 : Rat := ((99902574782544222179111059399575946113833528886824960573124466555632858752228029977453578668416873572440695662587126748 : Rat) / 99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565)
def q11EdgeS001G016082P00LogH1 : Rat := ((94619931430940027729867403434476711342914686259331808110998135915684692644096202259537573083423 : Rat) / 282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485)
def q11EdgeS001G016082P00LogH2 : Rat := ((161175158878276087872546247702615185383974205963294783824294182654380768 : Rat) / 802723434888163817008133351691276580611968336168082813960229887369355965)
def q11EdgeS001G016082P00LogH3 : Rat := ((65349647846747727690468578515702905846087033115 : Rat) / 455499357399353072760843084399240449943036061017)
def q11EdgeS001G016082P00LogH4 : Rat := ((144237441442178032462204 : Rat) / 1292348370395650942000473)
def q11EdgeS001G016082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P00LogP1 : Rat := ((1929534194650450053121 : Rat) / 352458646471541166000129)
def q11EdgeS001G016082P00LogP2 : Rat := ((3723102208325360874395257110553111721840641 : Rat) / 124227097472550838025684477563429213620828016641)
def q11EdgeS001G016082P00LogP3 : Rat := ((7183853021142387313715531055435757316703457917541446714346690561 : Rat) / 43784914630263480927716364637705995306107363790986335306921630220146689)
def q11EdgeS001G016082P00LogP4 : Rat := ((13861490053637178843821444524643226979755922952388882470630111861252538622212999290881 : Rat) / 15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881)
def q11EdgeS001G016082P00LogP5 : Rat := ((26746219047300037590571378958997418061635540693218883188523733319202938923359516011467191424244281780889601 : Rat) / 5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649)
def q11EdgeS001G016082P00LogP6 : Rat := ((51607744229376605508595059161530092400261067592336981334794071554394743672960520771494957699662587012246069600176727453086494721 : Rat) / 1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721)
theorem q11EdgeS001G016082P00LogH6_exact : hsum (q11EdgeS001G016082P00LogY ^ 2) 6 0 = q11EdgeS001G016082P00LogH6 := by
  have hBridge1 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt2 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge6 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge8 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P00LogH5_exact : hsum (q11EdgeS001G016082P00LogY ^ 2) 5 1 = q11EdgeS001G016082P00LogH5 := by
  have hBridge1 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt2 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge6 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge8 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1929534194650450053121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 352458646471541166000129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH6)) = q11EdgeS001G016082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 5 0 q11EdgeS001G016082P00LogH6 q11EdgeS001G016082P00LogH5 q11EdgeS001G016082P00LogH6_exact hBridge32
theorem q11EdgeS001G016082P00LogH4_exact : hsum (q11EdgeS001G016082P00LogY ^ 2) 4 2 = q11EdgeS001G016082P00LogH4 := by
  have hBridge1 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt2 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge6 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge8 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogH4 = N3.frac (144237441442178032462204) (1292348370395650942000473) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3877045111186952826001419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1929534194650450053121 : Int) * (1 : Int) * (3877045111186952826001419 : Int) = (1929534194650450053121 : Int) * 352458646471541166000129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH5) = N3.frac (1929534194650450053121) (3877045111186952826001419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3877045111186952826001419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1292348370395650942000473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3877045111186952826001419 + (1929534194650450053121 : Int) * 9) * (1292348370395650942000473 : Int) = (144237441442178032462204 : Int) * 9 * 3877045111186952826001419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH5)) = N3.frac (144237441442178032462204) (1292348370395650942000473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1292348370395650942000473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1292348370395650942000473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144237441442178032462204 : Int) * 1292348370395650942000473 = (144237441442178032462204 : Int) * 1292348370395650942000473 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH5)) = q11EdgeS001G016082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 4 1 q11EdgeS001G016082P00LogH5 q11EdgeS001G016082P00LogH4 q11EdgeS001G016082P00LogH5_exact hBridge32
theorem q11EdgeS001G016082P00LogH3_exact : hsum (q11EdgeS001G016082P00LogY ^ 2) 3 3 = q11EdgeS001G016082P00LogH3 := by
  have hBridge1 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt2 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge6 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge8 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogH3 = N3.frac (65349647846747727690468578515702905846087033115) (455499357399353072760843084399240449943036061017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P00LogH4 = N3.frac (144237441442178032462204) (1292348370395650942000473) := rfl
  have hInt19 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1292348370395650942000473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455499357399353072760843084399240449943036061017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1929534194650450053121 : Int) * (144237441442178032462204 : Int) * (455499357399353072760843084399240449943036061017 : Int) = (278311075411574438919566458668555854224738684 : Int) * 352458646471541166000129 * 1292348370395650942000473 := rfl
  have hBridge23 : ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH4) = N3.frac (278311075411574438919566458668555854224738684) (455499357399353072760843084399240449943036061017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455499357399353072760843084399240449943036061017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455499357399353072760843084399240449943036061017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 455499357399353072760843084399240449943036061017 + (278311075411574438919566458668555854224738684 : Int) * 7) * (455499357399353072760843084399240449943036061017 : Int) = (65349647846747727690468578515702905846087033115 : Int) * 7 * 455499357399353072760843084399240449943036061017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH4)) = N3.frac (65349647846747727690468578515702905846087033115) (455499357399353072760843084399240449943036061017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455499357399353072760843084399240449943036061017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455499357399353072760843084399240449943036061017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65349647846747727690468578515702905846087033115 : Int) * 455499357399353072760843084399240449943036061017 = (65349647846747727690468578515702905846087033115 : Int) * 455499357399353072760843084399240449943036061017 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH4)) = q11EdgeS001G016082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 3 2 q11EdgeS001G016082P00LogH4 q11EdgeS001G016082P00LogH3 q11EdgeS001G016082P00LogH4_exact hBridge32
theorem q11EdgeS001G016082P00LogH2_exact : hsum (q11EdgeS001G016082P00LogY ^ 2) 2 4 = q11EdgeS001G016082P00LogH2 := by
  have hBridge1 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt2 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge6 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge8 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogH2 = N3.frac (161175158878276087872546247702615185383974205963294783824294182654380768) (802723434888163817008133351691276580611968336168082813960229887369355965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P00LogH3 = N3.frac (65349647846747727690468578515702905846087033115) (455499357399353072760843084399240449943036061017) := rfl
  have hInt19 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455499357399353072760843084399240449943036061017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160544686977632763401626670338255316122393667233616562792045977473871193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1929534194650450053121 : Int) * (65349647846747727690468578515702905846087033115 : Int) * (160544686977632763401626670338255316122393667233616562792045977473871193 : Int) = (126094380128664894183915472871973852316107745935644206449641036101915 : Int) * 352458646471541166000129 * 455499357399353072760843084399240449943036061017 := rfl
  have hBridge23 : ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH3) = N3.frac (126094380128664894183915472871973852316107745935644206449641036101915) (160544686977632763401626670338255316122393667233616562792045977473871193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160544686977632763401626670338255316122393667233616562792045977473871193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (802723434888163817008133351691276580611968336168082813960229887369355965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160544686977632763401626670338255316122393667233616562792045977473871193 + (126094380128664894183915472871973852316107745935644206449641036101915 : Int) * 5) * (802723434888163817008133351691276580611968336168082813960229887369355965 : Int) = (161175158878276087872546247702615185383974205963294783824294182654380768 : Int) * 5 * 160544686977632763401626670338255316122393667233616562792045977473871193 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH3)) = N3.frac (161175158878276087872546247702615185383974205963294783824294182654380768) (802723434888163817008133351691276580611968336168082813960229887369355965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (802723434888163817008133351691276580611968336168082813960229887369355965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (802723434888163817008133351691276580611968336168082813960229887369355965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161175158878276087872546247702615185383974205963294783824294182654380768 : Int) * 802723434888163817008133351691276580611968336168082813960229887369355965 = (161175158878276087872546247702615185383974205963294783824294182654380768 : Int) * 802723434888163817008133351691276580611968336168082813960229887369355965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH3)) = q11EdgeS001G016082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 2 3 q11EdgeS001G016082P00LogH3 q11EdgeS001G016082P00LogH2 q11EdgeS001G016082P00LogH3_exact hBridge32
theorem q11EdgeS001G016082P00LogH1_exact : hsum (q11EdgeS001G016082P00LogY ^ 2) 1 5 = q11EdgeS001G016082P00LogH1 := by
  have hBridge1 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt2 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge6 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge8 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogH1 = N3.frac (94619931430940027729867403434476711342914686259331808110998135915684692644096202259537573083423) (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P00LogH2 = N3.frac (161175158878276087872546247702615185383974205963294783824294182654380768) (802723434888163817008133351691276580611968336168082813960229887369355965) := rfl
  have hInt19 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (802723434888163817008133351691276580611968336168082813960229887369355965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1929534194650450053121 : Int) * (161175158878276087872546247702615185383974205963294783824294182654380768 : Int) * (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 : Int) = (310992980383852785976786994918191714117722521563803279341732600461603738389854239328960776928 : Int) * 352458646471541166000129 * 802723434888163817008133351691276580611968336168082813960229887369355965 := rfl
  have hBridge23 : ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH2) = N3.frac (310992980383852785976786994918191714117722521563803279341732600461603738389854239328960776928) (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 + (310992980383852785976786994918191714117722521563803279341732600461603738389854239328960776928 : Int) * 3) * (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 : Int) = (94619931430940027729867403434476711342914686259331808110998135915684692644096202259537573083423 : Int) * 3 * 282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH2)) = N3.frac (94619931430940027729867403434476711342914686259331808110998135915684692644096202259537573083423) (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94619931430940027729867403434476711342914686259331808110998135915684692644096202259537573083423 : Int) * 282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 = (94619931430940027729867403434476711342914686259331808110998135915684692644096202259537573083423 : Int) * 282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH2)) = q11EdgeS001G016082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 1 4 q11EdgeS001G016082P00LogH2 q11EdgeS001G016082P00LogH1 q11EdgeS001G016082P00LogH2_exact hBridge32
theorem q11EdgeS001G016082P00LogH0_exact : hsum (q11EdgeS001G016082P00LogY ^ 2) 0 6 = q11EdgeS001G016082P00LogH0 := by
  have hBridge1 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt2 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge6 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge8 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P00LogH0 = N3.frac (99902574782544222179111059399575946113833528886824960573124466555632858752228029977453578668416873572440695662587126748) (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P00LogH1 = N3.frac (94619931430940027729867403434476711342914686259331808110998135915684692644096202259537573083423) (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485) := rfl
  have hInt19 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1929534194650450053121 : Int) * (94619931430940027729867403434476711342914686259331808110998135915684692644096202259537573083423 : Int) * (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 : Int) = (182572393191479672493647668592673318635063261497998916266370874087336831549852980792756742598989267707069910114513183 : Int) * 352458646471541166000129 * 282926815351668524831671849318675558886390891213304014494969209945669266717119044060625836919485 := rfl
  have hBridge23 : ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH1) = N3.frac (182572393191479672493647668592673318635063261497998916266370874087336831549852980792756742598989267707069910114513183) (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 + (182572393191479672493647668592673318635063261497998916266370874087336831549852980792756742598989267707069910114513183 : Int) * 1) * (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 : Int) = (99902574782544222179111059399575946113833528886824960573124466555632858752228029977453578668416873572440695662587126748 : Int) * 1 * 99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH1)) = N3.frac (99902574782544222179111059399575946113833528886824960573124466555632858752228029977453578668416873572440695662587126748) (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99902574782544222179111059399575946113833528886824960573124466555632858752228029977453578668416873572440695662587126748 : Int) * 99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 = (99902574782544222179111059399575946113833528886824960573124466555632858752228029977453578668416873572440695662587126748 : Int) * 99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P00LogY ^ 2) * q11EdgeS001G016082P00LogH1)) = q11EdgeS001G016082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 0 5 q11EdgeS001G016082P00LogH1 q11EdgeS001G016082P00LogH0 q11EdgeS001G016082P00LogH1_exact hBridge32
theorem q11EdgeS001G016082P00LogP0_exact : (q11EdgeS001G016082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P00LogP0 := by
  have hBridge1 : q11EdgeS001G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P00LogP1_exact : (q11EdgeS001G016082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P00LogP1 := by
  have hBridge1 : q11EdgeS001G016082P00LogP1 = N3.frac (1929534194650450053121) (352458646471541166000129) := rfl
  have hBridge2 : q11EdgeS001G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt4 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge8 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge10 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1929534194650450053121 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 1 * 352458646471541166000129 := rfl
  have hBridge15 : (q11EdgeS001G016082P00LogP0 * (q11EdgeS001G016082P00LogY ^ 2)) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1929534194650450053121 : Int) * 352458646471541166000129 = (1929534194650450053121 : Int) * 352458646471541166000129 := rfl
  have hBridge19 : (q11EdgeS001G016082P00LogP0 * (q11EdgeS001G016082P00LogY ^ 2)) = q11EdgeS001G016082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 0 q11EdgeS001G016082P00LogP0 q11EdgeS001G016082P00LogP1 q11EdgeS001G016082P00LogP0_exact hBridge19
theorem q11EdgeS001G016082P00LogP2_exact : (q11EdgeS001G016082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P00LogP2 := by
  have hBridge1 : q11EdgeS001G016082P00LogP2 = N3.frac (3723102208325360874395257110553111721840641) (124227097472550838025684477563429213620828016641) := rfl
  have hBridge2 : q11EdgeS001G016082P00LogP1 = N3.frac (1929534194650450053121) (352458646471541166000129) := rfl
  have hBridge3 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt4 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge8 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge10 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge9.trans hBridge8
  have hInt11 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124227097472550838025684477563429213620828016641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1929534194650450053121 : Int) * (1929534194650450053121 : Int) * (124227097472550838025684477563429213620828016641 : Int) = (3723102208325360874395257110553111721840641 : Int) * 352458646471541166000129 * 352458646471541166000129 := rfl
  have hBridge15 : (q11EdgeS001G016082P00LogP1 * (q11EdgeS001G016082P00LogY ^ 2)) = N3.frac (3723102208325360874395257110553111721840641) (124227097472550838025684477563429213620828016641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124227097472550838025684477563429213620828016641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124227097472550838025684477563429213620828016641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3723102208325360874395257110553111721840641 : Int) * 124227097472550838025684477563429213620828016641 = (3723102208325360874395257110553111721840641 : Int) * 124227097472550838025684477563429213620828016641 := rfl
  have hBridge19 : (q11EdgeS001G016082P00LogP1 * (q11EdgeS001G016082P00LogY ^ 2)) = q11EdgeS001G016082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 1 q11EdgeS001G016082P00LogP1 q11EdgeS001G016082P00LogP2 q11EdgeS001G016082P00LogP1_exact hBridge19
theorem q11EdgeS001G016082P00LogP3_exact : (q11EdgeS001G016082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P00LogP3 := by
  have hBridge1 : q11EdgeS001G016082P00LogP3 = N3.frac (7183853021142387313715531055435757316703457917541446714346690561) (43784914630263480927716364637705995306107363790986335306921630220146689) := rfl
  have hBridge2 : q11EdgeS001G016082P00LogP2 = N3.frac (3723102208325360874395257110553111721840641) (124227097472550838025684477563429213620828016641) := rfl
  have hBridge3 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt4 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge8 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge10 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge9.trans hBridge8
  have hInt11 : (124227097472550838025684477563429213620828016641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43784914630263480927716364637705995306107363790986335306921630220146689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3723102208325360874395257110553111721840641 : Int) * (1929534194650450053121 : Int) * (43784914630263480927716364637705995306107363790986335306921630220146689 : Int) = (7183853021142387313715531055435757316703457917541446714346690561 : Int) * 124227097472550838025684477563429213620828016641 * 352458646471541166000129 := rfl
  have hBridge15 : (q11EdgeS001G016082P00LogP2 * (q11EdgeS001G016082P00LogY ^ 2)) = N3.frac (7183853021142387313715531055435757316703457917541446714346690561) (43784914630263480927716364637705995306107363790986335306921630220146689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43784914630263480927716364637705995306107363790986335306921630220146689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43784914630263480927716364637705995306107363790986335306921630220146689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7183853021142387313715531055435757316703457917541446714346690561 : Int) * 43784914630263480927716364637705995306107363790986335306921630220146689 = (7183853021142387313715531055435757316703457917541446714346690561 : Int) * 43784914630263480927716364637705995306107363790986335306921630220146689 := rfl
  have hBridge19 : (q11EdgeS001G016082P00LogP2 * (q11EdgeS001G016082P00LogY ^ 2)) = q11EdgeS001G016082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 2 q11EdgeS001G016082P00LogP2 q11EdgeS001G016082P00LogP3 q11EdgeS001G016082P00LogP2_exact hBridge19
theorem q11EdgeS001G016082P00LogP4_exact : (q11EdgeS001G016082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P00LogP4 := by
  have hBridge1 : q11EdgeS001G016082P00LogP4 = N3.frac (13861490053637178843821444524643226979755922952388882470630111861252538622212999290881) (15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881) := rfl
  have hBridge2 : q11EdgeS001G016082P00LogP3 = N3.frac (7183853021142387313715531055435757316703457917541446714346690561) (43784914630263480927716364637705995306107363790986335306921630220146689) := rfl
  have hBridge3 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt4 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge8 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge10 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge9.trans hBridge8
  have hInt11 : (43784914630263480927716364637705995306107363790986335306921630220146689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7183853021142387313715531055435757316703457917541446714346690561 : Int) * (1929534194650450053121 : Int) * (15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881 : Int) = (13861490053637178843821444524643226979755922952388882470630111861252538622212999290881 : Int) * 43784914630263480927716364637705995306107363790986335306921630220146689 * 352458646471541166000129 := rfl
  have hBridge15 : (q11EdgeS001G016082P00LogP3 * (q11EdgeS001G016082P00LogY ^ 2)) = N3.frac (13861490053637178843821444524643226979755922952388882470630111861252538622212999290881) (15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13861490053637178843821444524643226979755922952388882470630111861252538622212999290881 : Int) * 15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881 = (13861490053637178843821444524643226979755922952388882470630111861252538622212999290881 : Int) * 15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881 := rfl
  have hBridge19 : (q11EdgeS001G016082P00LogP3 * (q11EdgeS001G016082P00LogY ^ 2)) = q11EdgeS001G016082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 3 q11EdgeS001G016082P00LogP3 q11EdgeS001G016082P00LogP4 q11EdgeS001G016082P00LogP3_exact hBridge19
theorem q11EdgeS001G016082P00LogP5_exact : (q11EdgeS001G016082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P00LogP5 := by
  have hBridge1 : q11EdgeS001G016082P00LogP5 = N3.frac (26746219047300037590571378958997418061635540693218883188523733319202938923359516011467191424244281780889601) (5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649) := rfl
  have hBridge2 : q11EdgeS001G016082P00LogP4 = N3.frac (13861490053637178843821444524643226979755922952388882470630111861252538622212999290881) (15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881) := rfl
  have hBridge3 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt4 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge8 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge10 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge9.trans hBridge8
  have hInt11 : (15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13861490053637178843821444524643226979755922952388882470630111861252538622212999290881 : Int) * (1929534194650450053121 : Int) * (5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649 : Int) = (26746219047300037590571378958997418061635540693218883188523733319202938923359516011467191424244281780889601 : Int) * 15432371746454646809000282690109575939257684975271128063361956906127414548206493312397772922881 * 352458646471541166000129 := rfl
  have hBridge15 : (q11EdgeS001G016082P00LogP4 * (q11EdgeS001G016082P00LogY ^ 2)) = N3.frac (26746219047300037590571378958997418061635540693218883188523733319202938923359516011467191424244281780889601) (5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26746219047300037590571378958997418061635540693218883188523733319202938923359516011467191424244281780889601 : Int) * 5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649 = (26746219047300037590571378958997418061635540693218883188523733319202938923359516011467191424244281780889601 : Int) * 5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649 := rfl
  have hBridge19 : (q11EdgeS001G016082P00LogP4 * (q11EdgeS001G016082P00LogY ^ 2)) = q11EdgeS001G016082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 4 q11EdgeS001G016082P00LogP4 q11EdgeS001G016082P00LogP5 q11EdgeS001G016082P00LogP4_exact hBridge19
theorem q11EdgeS001G016082P00LogP6_exact : (q11EdgeS001G016082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P00LogP6 := by
  have hBridge1 : q11EdgeS001G016082P00LogP6 = N3.frac (51607744229376605508595059161530092400261067592336981334794071554394743672960520771494957699662587012246069600176727453086494721) (1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721) := rfl
  have hBridge2 : q11EdgeS001G016082P00LogP5 = N3.frac (26746219047300037590571378958997418061635540693218883188523733319202938923359516011467191424244281780889601) (5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649) := rfl
  have hBridge3 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hInt4 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge8 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge10 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge9.trans hBridge8
  have hInt11 : (5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26746219047300037590571378958997418061635540693218883188523733319202938923359516011467191424244281780889601 : Int) * (1929534194650450053121 : Int) * (1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721 : Int) = (51607744229376605508595059161530092400261067592336981334794071554394743672960520771494957699662587012246069600176727453086494721 : Int) * 5439272857601058682179131548962723970647189034108743363101350673538846650218809654363317559590066416621834131953051649 * 352458646471541166000129 := rfl
  have hBridge15 : (q11EdgeS001G016082P00LogP5 * (q11EdgeS001G016082P00LogY ^ 2)) = N3.frac (51607744229376605508595059161530092400261067592336981334794071554394743672960520771494957699662587012246069600176727453086494721) (1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51607744229376605508595059161530092400261067592336981334794071554394743672960520771494957699662587012246069600176727453086494721 : Int) * 1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721 = (51607744229376605508595059161530092400261067592336981334794071554394743672960520771494957699662587012246069600176727453086494721 : Int) * 1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721 := rfl
  have hBridge19 : (q11EdgeS001G016082P00LogP5 * (q11EdgeS001G016082P00LogY ^ 2)) = q11EdgeS001G016082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00LogY ^ 2) 5 q11EdgeS001G016082P00LogP5 q11EdgeS001G016082P00LogP6 q11EdgeS001G016082P00LogP5_exact hBridge19
def q11EdgeS001G016082P00LogPositive : QI := ⟨((1687250062733 : Rat) / 1099511627776), ((1687250062735 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P00LogPositive_exact : logPos q11EdgeS001G016082P00LogArgument q11EdgeS001G016082P00LogK = q11EdgeS001G016082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P00LogArgument q11EdgeS001G016082P00LogK q11EdgeS001G016082P00LogDown q11EdgeS001G016082P00LogUp q11EdgeS001G016082P00LogY q11EdgeS001G016082P00LogH0 q11EdgeS001G016082P00LogP6 q11EdgeS001G016082P00LogPositive
    q11EdgeS001G016082P00LogDown_exact q11EdgeS001G016082P00LogUp_exact q11EdgeS001G016082P00LogY_exact q11EdgeS001G016082P00LogH0_exact q11EdgeS001G016082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P00LogDown = N3.frac (318804370433) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G016082P00LogUp = N3.frac (1275217481733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P00LogY = N3.frac (43926463489) (593682277377) := rfl
  have hBridge7 : q11EdgeS001G016082P00LogH0 = N3.frac (99902574782544222179111059399575946113833528886824960573124466555632858752228029977453578668416873572440695662587126748) (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565) := rfl
  have hBridge8 : q11EdgeS001G016082P00LogP6 = N3.frac (51607744229376605508595059161530092400261067592336981334794071554394743672960520771494957699662587012246069600176727453086494721) (1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318804370433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318804370432 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (593682277377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593682277376 rfl
  have hInt15 : (0 : Int) * 593682277377 ≤ (43926463489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43926463489 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G016082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43926463489 : Int) * (99902574782544222179111059399575946113833528886824960573124466555632858752228029977453578668416873572440695662587126748 : Int) * (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 : Int) = (4388366803642520890078625969191583059051939944471143443749216394808608357268438656207012116570603034411345214640394086377437303772 : Int) * 593682277377 * 99720002389352742506617411730983272795198465625326961656858095681545521920678176996660821925817884304733625752472613565 := rfl
  have hBridge21 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0) = N3.frac (4388366803642520890078625969191583059051939944471143443749216394808608357268438656207012116570603034411345214640394086377437303772) (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4388366803642520890078625969191583059051939944471143443749216394808608357268438656207012116570603034411345214640394086377437303772 : Int) * (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 : Int) = (8776733607285041780157251938383166118103879888942286887498432789617216714536877312414024233141206068822690429280788172754874607544 : Int) * 1 * 59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) = N3.frac (8776733607285041780157251938383166118103879888942286887498432789617216714536877312414024233141206068822690429280788172754874607544) (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1138159425015008066499584822306826682272800682515129633281084867163375565905856321641816135677026186491633095779116887894586470864204808765730904774562817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43926463489 : Int) * (51607744229376605508595059161530092400261067592336981334794071554394743672960520771494957699662587012246069600176727453086494721 : Int) * (1138159425015008066499584822306826682272800682515129633281084867163375565905856321641816135677026186491633095779116887894586470864204808765730904774562817 : Int) = (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569 : Int) * 593682277377 * 1917118749179461016753457875231086043201322050292956985678452522783662219406990424484881069889553100375390820261246485982091302430704677662721 := rfl
  have hBridge31 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) = N3.frac (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569) (1138159425015008066499584822306826682272800682515129633281084867163375565905856321641816135677026186491633095779116887894586470864204808765730904774562817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (593682277377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43926463489 : Int) * (43926463489 : Int) * (352458646471541166000129 : Int) = (1929534194650450053121 : Int) * 593682277377 * 593682277377 := rfl
  have hBridge36 : (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) = N3.frac (1929534194650450053121) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G016082P00LogY ^ 2) = (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogY) := pow_two q11EdgeS001G016082P00LogY
  have hBridge38 : (q11EdgeS001G016082P00LogY ^ 2) = N3.frac (1929534194650450053121) (352458646471541166000129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 352458646471541166000129 - (1929534194650450053121 : Int) * 1) * (352458646471541166000129 : Int) = (350529112276890715947008 : Int) * 1 * 352458646471541166000129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2)) = N3.frac (350529112276890715947008) (352458646471541166000129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1138159425015008066499584822306826682272800682515129633281084867163375565905856321641816135677026186491633095779116887894586470864204808765730904774562817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352458646471541166000129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1131928573391660316799863286414133388202187494976138810168558830575557664777987417354360416963143609554962428673410000146287806899765510629173803702288384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350529112276890715947008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569 : Int) * 352458646471541166000129 * (1131928573391660316799863286414133388202187494976138810168558830575557664777987417354360416963143609554962428673410000146287806899765510629173803702288384 : Int) = (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569 : Int) * 1138159425015008066499584822306826682272800682515129633281084867163375565905856321641816135677026186491633095779116887894586470864204808765730904774562817 * (350529112276890715947008 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))) = N3.frac (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569) (1131928573391660316799863286414133388202187494976138810168558830575557664777987417354360416963143609554962428673410000146287806899765510629173803702288384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1131928573391660316799863286414133388202187494976138810168558830575557664777987417354360416963143609554962428673410000146287806899765510629173803702288384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569 : Int) * (565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192 : Int) = (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569 : Int) * 1 * 1131928573391660316799863286414133388202187494976138810168558830575557664777987417354360416963143609554962428673410000146287806899765510629173803702288384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2)))) = N3.frac (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569) (565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G016082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G016082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G016082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G016082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275217481733 : Int) * 274877906944 - (318804370433 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G016082P00LogUp - q11EdgeS001G016082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275217481732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318804370433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1275217481732 : Int) = (1 : Int) * 1099511627776 * (318804370433 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G016082P00LogUp - q11EdgeS001G016082P00LogDown) / q11EdgeS001G016082P00LogDown) = N3.frac (1) (1275217481732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8776733607285041780157251938383166118103879888942286887498432789617216714536877312414024233141206068822690429280788172754874607544 : Int) * 565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192 - (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569 : Int) * 59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005) * (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) = (4614750960078443035405017889498534901244167731882636634202327102192269646321440243221784355362835472129282299902821373108612695864039472042786614575756233 : Int) * 59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 * 565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) = N3.frac (4614750960078443035405017889498534901244167731882636634202327102192269646321440243221784355362835472129282299902821373108612695864039472042786614575756233) (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G016082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4614750960078443035405017889498534901244167731882636634202327102192269646321440243221784355362835472129282299902821373108612695864039472042786614575756233 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560) * (2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 : Int) = (4555451528393775882811144339701910569718363254135550948383121513987059654065413418780036968823283420381804833479213145143355005884123572627929047697252528740198088945529 : Int) * 31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) + ((q11EdgeS001G016082P00LogK : Rat) * L2.lo)) = N3.frac (4555451528393775882811144339701910569718363254135550948383121513987059654065413418780036968823283420381804833479213145143355005884123572627929047697252528740198088945529) (2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8776733607285041780157251938383166118103879888942286887498432789617216714536877312414024233141206068822690429280788172754874607544 : Int) * 565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192 + (2266945692641361903104057141944746557194864159662951546787306269467774185443814072207499371341828056012712572175915846415507870720997741569 : Int) * 59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005) * (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) = (4614750960078692399431208439307876347529781654003928069259890026862416250011081698382183174910778297060129900988982771491552046607145177908565924327328823 : Int) * 59201998118550817628309296489291425064546273583140161006683471454739314404964295267682290885352216507390163198078356510092462819005 * 565964286695830158399931643207066694101093747488069405084279415287778832388993708677180208481571804777481214336705000073143903449882755314586901851144192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) = N3.frac (4614750960078692399431208439307876347529781654003928069259890026862416250011081698382183174910778297060129900988982771491552046607145177908565924327328823) (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275217481732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4614750960078692399431208439307876347529781654003928069259890026862416250011081698382183174910778297060129900988982771491552046607145177908565924327328823 : Int) * 1275217481732 + (1 : Int) * 31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560) * (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) = (4614750960103102381425803251400130623900431985351012318935242576799172724953979768741362376340127065546940779901656572443345580487747656795963278784334903 : Int) * 31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 * 1275217481732 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) + ((q11EdgeS001G016082P00LogUp - q11EdgeS001G016082P00LogDown) / q11EdgeS001G016082P00LogDown)) = N3.frac (4614750960103102381425803251400130623900431985351012318935242576799172724953979768741362376340127065546940779901656572443345580487747656795963278784334903) (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G016082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4614750960103102381425803251400130623900431985351012318935242576799172724953979768741362376340127065546940779901656572443345580487747656795963278784334903 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560) * (2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 : Int) = (4555451528396127581313021307459911614953067914000086568222220996221117148533321349268741048693515134761320319522361958186973762960458119171166971661568493733160407289991 : Int) * 31128035768270658711996240376388668175560156111843817279635367840827835781394653977244911466486449262761466788518775004022914689743551542302279601812930560 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) + ((q11EdgeS001G016082P00LogUp - q11EdgeS001G016082P00LogDown) / q11EdgeS001G016082P00LogDown)) + ((q11EdgeS001G016082P00LogK : Rat) * L2.hi)) = N3.frac (4555451528396127581313021307459911614953067914000086568222220996221117148533321349268741048693515134761320319522361958186973762960458119171166971661568493733160407289991) (2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687250062733 : Int) * 2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 ≤ (4555451528393775882811144339701910569718363254135550948383121513987059654065413418780036968823283420381804833479213145143355005884123572627929047697252528740198088945529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2230742546085697482771087875741943664497494491459876976697506928758437756666015638731785177802906918162425695127192702880109546769876856996443797619423381183022187413504 rfl
  have hInt114 : (4555451528393775882811144339701910569718363254135550948383121513987059654065413418780036968823283420381804833479213145143355005884123572627929047697252528740198088945529 : Int) * 1099511627776 < ((1687250062733 : Int)+1) * 2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737858277151784465318153187985308168041125132853841559644672163727737378125802405667944690750869752556860917242227825915410729275307425525975140236576618816977812586495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) + ((q11EdgeS001G016082P00LogK : Rat) * L2.lo))) = N3.frac (1687250062733) 1099511627776 := root129_rdn_cert (1687250062733 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687250062735 : Int)-1) * 2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 < (4555451528396127581313021307459911614953067914000086568222220996221117148533321349268741048693515134761320319522361958186973762960458119171166971661568493733160407289991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847861570685340945564645305934220366226849890767549361522676603853826266808679633222842432969308136945499884949332656651105228023056318133990467559654408333141282390015 rfl
  have hInt118 : (4555451528396127581313021307459911614953067914000086568222220996221117148533321349268741048693515134761320319522361958186973762960458119171166971661568493733160407289991 : Int) * 1099511627776 ≤ (1687250062735 : Int) * 2968600823237481948089241063727251832538619624313718536342179092486175134791818044399729868553776670719286612369420528795520276045184282522418937856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1120739252552141002524595757793031466311769733546169174819502488632348867983138411176887435584468533773786727420087872144415048022127964388428470296345591666858717609984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) + ((q11EdgeS001G016082P00LogUp - q11EdgeS001G016082P00LogDown) / q11EdgeS001G016082P00LogDown)) + ((q11EdgeS001G016082P00LogK : Rat) * L2.hi))) = N3.frac (1687250062735) 1099511627776 := root129_rup_cert (1687250062735 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G016082P00LogPositive.lo = N3.frac (1687250062733) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G016082P00LogPositive.hi = N3.frac (1687250062735) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687250062733 : Int) * 1099511627776 = (1687250062733 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) + ((q11EdgeS001G016082P00LogK : Rat) * L2.lo))) = q11EdgeS001G016082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687250062735 : Int) * 1099511627776 = (1687250062735 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P00LogY * q11EdgeS001G016082P00LogP6) / ((1 : Rat) - (q11EdgeS001G016082P00LogY ^ 2))))) + ((q11EdgeS001G016082P00LogUp - q11EdgeS001G016082P00LogDown) / q11EdgeS001G016082P00LogDown)) + ((q11EdgeS001G016082P00LogK : Rat) * L2.hi))) = q11EdgeS001G016082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G016082P00LogValue : QI := ⟨((1687250062733 : Rat) / 1099511627776), ((1687250062735 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P00LogValue_exact : logI q11EdgeS001G016082P00LogArgument = q11EdgeS001G016082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P00LogArgument q11EdgeS001G016082P00LogK q11EdgeS001G016082P00LogPositive q11EdgeS001G016082P00LogValue q11EdgeS001G016082P00LogK_exact q11EdgeS001G016082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P00LogArgument = N3.frac (28422098047920890648324320068728441554561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (28422098047920890648324320068728441554561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28422098047920890648324320068728441554560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P00LogPositive.lo = N3.frac (1687250062733) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082P00LogPositive.hi = N3.frac (1687250062735) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082P00LogValue.lo = N3.frac (1687250062733) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082P00LogValue.hi = N3.frac (1687250062735) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1687250062733 : Int) * 1099511627776 = (1687250062733 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082P00LogPositive.lo = q11EdgeS001G016082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1687250062735 : Int) * 1099511627776 = (1687250062735 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082P00LogPositive.hi = q11EdgeS001G016082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P00AtanMagnitude : Rat := ((168409962118770672831 : Rat) / 7757751418750000000)
def q11EdgeS001G016082P00AtanReduced : Rat := ((7757751418750000000 : Rat) / 168409962118770672831)
def q11EdgeS001G016082P00AtanRatio : Rat := ((7757751418750000000 : Rat) / 168409962118770672831)
def q11EdgeS001G016082P00AtanDown : Rat := ((50648653933 : Rat) / 1099511627776)
def q11EdgeS001G016082P00AtanUp : Rat := ((25324326967 : Rat) / 549755813888)
def q11EdgeS001G016082P00AtanIndex : Nat := 0
theorem q11EdgeS001G016082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P00AtanArgument = q11EdgeS001G016082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P00AtanArgument = N3.frac (168409962118770672831) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (168409962118770672831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168409962118770672831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P00AtanMagnitude = N3.frac (168409962118770672831) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168409962118770672831 : Int) * 7757751418750000000 = (168409962118770672831 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082P00AtanArgument = q11EdgeS001G016082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P00AtanMagnitude = q11EdgeS001G016082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P00AtanMagnitude = N3.frac (168409962118770672831) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (168409962118770672831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160652210700020672830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (168409962118770672831 : Int) = (7757751418750000000 : Int) * 1 * (168409962118770672831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P00AtanMagnitude) = N3.frac (7757751418750000000) (168409962118770672831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P00AtanReduced = N3.frac (7757751418750000000) (168409962118770672831) := rfl
  have hInt14 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 168409962118770672831 = (7757751418750000000 : Int) * 168409962118770672831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P00AtanMagnitude) = q11EdgeS001G016082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P00AtanIndex_exact : atIdx q11EdgeS001G016082P00AtanReduced = q11EdgeS001G016082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P00AtanReduced = N3.frac (7757751418750000000) (168409962118770672831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (168409962118770672831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168409962118770672830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7757751418750000000 : Int) * 8 < (1 : Int) * 168409962118770672831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106347950768770672830 rfl
  have hBridge13 : q11EdgeS001G016082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P00AtanIndex]
theorem q11EdgeS001G016082P00AtanRatio_exact : (q11EdgeS001G016082P00AtanReduced - (q11EdgeS001G016082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P00AtanReduced * ((q11EdgeS001G016082P00AtanIndex : Rat) / 4)) = q11EdgeS001G016082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P00AtanReduced = N3.frac (7757751418750000000) (168409962118770672831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 1 - (0 : Int) * 168409962118770672831) * (168409962118770672831 : Int) = (7757751418750000000 : Int) * 168409962118770672831 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P00AtanReduced - ((q11EdgeS001G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (7757751418750000000) (168409962118770672831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 168409962118770672831 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P00AtanReduced * ((q11EdgeS001G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P00AtanReduced * ((q11EdgeS001G016082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7757751418750000000 : Int) * 1 * (168409962118770672831 : Int) = (7757751418750000000 : Int) * 168409962118770672831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P00AtanReduced - ((q11EdgeS001G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P00AtanReduced * ((q11EdgeS001G016082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7757751418750000000) (168409962118770672831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P00AtanRatio = N3.frac (7757751418750000000) (168409962118770672831) := rfl
  have hInt35 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168409962118770672831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7757751418750000000 : Int) * 168409962118770672831 = (7757751418750000000 : Int) * 168409962118770672831 := rfl
  have hBridge38 : ((q11EdgeS001G016082P00AtanReduced - ((q11EdgeS001G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P00AtanReduced * ((q11EdgeS001G016082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P00AtanDown_exact : rdn q11EdgeS001G016082P00AtanRatio = q11EdgeS001G016082P00AtanDown := by
  have hBridge1 : q11EdgeS001G016082P00AtanRatio = N3.frac (7757751418750000000) (168409962118770672831) := rfl
  have hInt2 : 0 < (168409962118770672831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50648653933 : Int) * 168409962118770672831 ≤ (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88130655593115605677 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 < ((50648653933 : Int)+1) * 168409962118770672831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80279306525655067153 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P00AtanRatio) = N3.frac (50648653933) 1099511627776 := root129_rdn_cert (50648653933 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50648653933 : Int) * 1099511627776 = (50648653933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P00AtanRatio) = q11EdgeS001G016082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P00AtanUp_exact : rup q11EdgeS001G016082P00AtanRatio = q11EdgeS001G016082P00AtanUp := by
  have hBridge1 : q11EdgeS001G016082P00AtanRatio = N3.frac (7757751418750000000) (168409962118770672831) := rfl
  have hInt2 : 0 < (168409962118770672831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50648653934 : Int)-1) * 168409962118770672831 < (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88130655593115605676 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 ≤ (50648653934 : Int) * 168409962118770672831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80279306525655067154 rfl
  have hBridge5 : (rup q11EdgeS001G016082P00AtanRatio) = N3.frac (50648653934) 1099511627776 := root129_rup_cert (50648653934 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P00AtanUp = N3.frac (25324326967) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50648653934 : Int) * 549755813888 = (25324326967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P00AtanRatio) = q11EdgeS001G016082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P00AtanH0 : Rat := ((8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G016082P00AtanH1 : Rat := ((2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G016082P00AtanH2 : Rat := ((1222572234366894420259627542923612408071763419974286091159165954515302214813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G016082P00AtanH3 : Rat := ((144450281148932853137921523488723458802623659990319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G016082P00AtanH4 : Rat := ((13275096440453897754451535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G016082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P00AtanP1 : Rat := ((2565286145224796368489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G016082P00AtanP2 : Rat := ((6580693006882295044112825977095842272143121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G016082P00AtanP3 : Rat := ((16881360596532857012552894105626456856272436191837053048062514169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G016082P00AtanP4 : Rat := ((43305520450829541688821915309605504400807737991966233358978728762437990067642307620641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G016082P00AtanP5 : Rat := ((111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G016082P00AtanP6 : Rat := ((284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G016082P00AtanH6_exact : hsum (-q11EdgeS001G016082P00AtanDown ^ 2) 6 0 = q11EdgeS001G016082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge8 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (-2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P00AtanH5_exact : hsum (-q11EdgeS001G016082P00AtanDown ^ 2) 5 1 = q11EdgeS001G016082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge8 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (-2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2565286145224796368489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH6)) = q11EdgeS001G016082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P00AtanDown ^ 2) 5 0 q11EdgeS001G016082P00AtanH6 q11EdgeS001G016082P00AtanH5 q11EdgeS001G016082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b2372085ef2bf59 : q11EdgeS001G016082P00AtanH4 = N3.frac (13275096440453897754451535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanH4_exact : hsum (-q11EdgeS001G016082P00AtanDown ^ 2) 4 2 = q11EdgeS001G016082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge8 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (-2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P00AtanH4 = N3.frac (13275096440453897754451535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b2372085ef2bf59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2565286145224796368489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2565286145224796368489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH5) = N3.frac (-2565286145224796368489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2565286145224796368489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275096440453897754451535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH5)) = N3.frac (13275096440453897754451535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275096440453897754451535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275096440453897754451535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH5)) = q11EdgeS001G016082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P00AtanDown ^ 2) 4 1 q11EdgeS001G016082P00AtanH5 q11EdgeS001G016082P00AtanH4 q11EdgeS001G016082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_228e1c238305a12d : q11EdgeS001G016082P00AtanH3 = N3.frac (144450281148932853137921523488723458802623659990319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanH3_exact : hsum (-q11EdgeS001G016082P00AtanDown ^ 2) 3 3 = q11EdgeS001G016082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge8 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (-2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P00AtanH3 = N3.frac (144450281148932853137921523488723458802623659990319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_228e1c238305a12d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P00AtanH4 = N3.frac (13275096440453897754451535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b2372085ef2bf59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2565286145224796368489 : Int) * (13275096440453897754451535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-34054420975219394891896421455508591901951680615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH4) = N3.frac (-34054420975219394891896421455508591901951680615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-34054420975219394891896421455508591901951680615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144450281148932853137921523488723458802623659990319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH4)) = N3.frac (144450281148932853137921523488723458802623659990319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144450281148932853137921523488723458802623659990319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144450281148932853137921523488723458802623659990319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH4)) = q11EdgeS001G016082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P00AtanDown ^ 2) 3 2 q11EdgeS001G016082P00AtanH4 q11EdgeS001G016082P00AtanH3 q11EdgeS001G016082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d09303fd6e3b51f5 : q11EdgeS001G016082P00AtanH2 = N3.frac (1222572234366894420259627542923612408071763419974286091159165954515302214813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanH2_exact : hsum (-q11EdgeS001G016082P00AtanDown ^ 2) 2 4 = q11EdgeS001G016082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge8 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (-2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P00AtanH2 = N3.frac (1222572234366894420259627542923612408071763419974286091159165954515302214813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d09303fd6e3b51f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P00AtanH3 = N3.frac (144450281148932853137921523488723458802623659990319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_228e1c238305a12d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2565286145224796368489 : Int) * (144450281148932853137921523488723458802623659990319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-370556304905184028319525018246024679336584112103569363821428596096657991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH3) = N3.frac (-370556304905184028319525018246024679336584112103569363821428596096657991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-370556304905184028319525018246024679336584112103569363821428596096657991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222572234366894420259627542923612408071763419974286091159165954515302214813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH3)) = N3.frac (1222572234366894420259627542923612408071763419974286091159165954515302214813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222572234366894420259627542923612408071763419974286091159165954515302214813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222572234366894420259627542923612408071763419974286091159165954515302214813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH3)) = q11EdgeS001G016082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P00AtanDown ^ 2) 2 3 q11EdgeS001G016082P00AtanH3 q11EdgeS001G016082P00AtanH2 q11EdgeS001G016082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_786e9385594b9e13 : q11EdgeS001G016082P00AtanH1 = N3.frac (2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanH1_exact : hsum (-q11EdgeS001G016082P00AtanDown ^ 2) 1 5 = q11EdgeS001G016082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge8 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (-2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P00AtanH1 = N3.frac (2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_786e9385594b9e13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P00AtanH2 = N3.frac (1222572234366894420259627542923612408071763419974286091159165954515302214813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d09303fd6e3b51f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2565286145224796368489 : Int) * (1222572234366894420259627542923612408071763419974286091159165954515302214813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3136247614357916901470990306441576963965530906241765133629385891926728277208727955955300982227557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH2) = N3.frac (-3136247614357916901470990306441576963965530906241765133629385891926728277208727955955300982227557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3136247614357916901470990306441576963965530906241765133629385891926728277208727955955300982227557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH2)) = N3.frac (2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH2)) = q11EdgeS001G016082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P00AtanDown ^ 2) 1 4 q11EdgeS001G016082P00AtanH2 q11EdgeS001G016082P00AtanH1 q11EdgeS001G016082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_525bee62efcd7e26 : q11EdgeS001G016082P00AtanH0 = N3.frac (8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanH0_exact : hsum (-q11EdgeS001G016082P00AtanDown ^ 2) 0 6 = q11EdgeS001G016082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge8 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (-2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P00AtanH0 = N3.frac (8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_525bee62efcd7e26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P00AtanH1 = N3.frac (2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_786e9385594b9e13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2565286145224796368489 : Int) * (2463928778874293228264779080319391115402158192415692184155203671142737054999431107320565909429517723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6320682359266875356841437585379622871376908887092275517046280612530950096193191897223142575905469908467977100833064230547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH1) = N3.frac (-6320682359266875356841437585379622871376908887092275517046280612530950096193191897223142575905469908467977100833064230547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6320682359266875356841437585379622871376908887092275517046280612530950096193191897223142575905469908467977100833064230547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH1)) = N3.frac (8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P00AtanDown ^ 2)) * q11EdgeS001G016082P00AtanH1)) = q11EdgeS001G016082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P00AtanDown ^ 2) 0 5 q11EdgeS001G016082P00AtanH1 q11EdgeS001G016082P00AtanH0 q11EdgeS001G016082P00AtanH1_exact hBridge33
theorem q11EdgeS001G016082P00AtanP0_exact : (q11EdgeS001G016082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9b2d1c820881a77 : q11EdgeS001G016082P00AtanP1 = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanP1_exact : (q11EdgeS001G016082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P00AtanP1 = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9b2d1c820881a77
  have hBridge2 : q11EdgeS001G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge10 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2565286145224796368489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P00AtanP0 * (q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2565286145224796368489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2565286145224796368489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P00AtanP0 * (q11EdgeS001G016082P00AtanDown ^ 2)) = q11EdgeS001G016082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00AtanDown ^ 2) 0 q11EdgeS001G016082P00AtanP0 q11EdgeS001G016082P00AtanP1 q11EdgeS001G016082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_399c337c234b547e : q11EdgeS001G016082P00AtanP2 = N3.frac (6580693006882295044112825977095842272143121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanP2_exact : (q11EdgeS001G016082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P00AtanP2 = N3.frac (6580693006882295044112825977095842272143121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_399c337c234b547e
  have hBridge2 : q11EdgeS001G016082P00AtanP1 = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9b2d1c820881a77
  have hBridge3 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge10 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2565286145224796368489 : Int) * (2565286145224796368489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6580693006882295044112825977095842272143121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P00AtanP1 * (q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (6580693006882295044112825977095842272143121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6580693006882295044112825977095842272143121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6580693006882295044112825977095842272143121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P00AtanP1 * (q11EdgeS001G016082P00AtanDown ^ 2)) = q11EdgeS001G016082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00AtanDown ^ 2) 1 q11EdgeS001G016082P00AtanP1 q11EdgeS001G016082P00AtanP2 q11EdgeS001G016082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_502d1fc634011ccc : q11EdgeS001G016082P00AtanP3 = N3.frac (16881360596532857012552894105626456856272436191837053048062514169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanP3_exact : (q11EdgeS001G016082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P00AtanP3 = N3.frac (16881360596532857012552894105626456856272436191837053048062514169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_502d1fc634011ccc
  have hBridge2 : q11EdgeS001G016082P00AtanP2 = N3.frac (6580693006882295044112825977095842272143121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_399c337c234b547e
  have hBridge3 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge10 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6580693006882295044112825977095842272143121 : Int) * (2565286145224796368489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (16881360596532857012552894105626456856272436191837053048062514169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P00AtanP2 * (q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (16881360596532857012552894105626456856272436191837053048062514169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16881360596532857012552894105626456856272436191837053048062514169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (16881360596532857012552894105626456856272436191837053048062514169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P00AtanP2 * (q11EdgeS001G016082P00AtanDown ^ 2)) = q11EdgeS001G016082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00AtanDown ^ 2) 2 q11EdgeS001G016082P00AtanP2 q11EdgeS001G016082P00AtanP3 q11EdgeS001G016082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b1f4cc22c5c9d3a : q11EdgeS001G016082P00AtanP4 = N3.frac (43305520450829541688821915309605504400807737991966233358978728762437990067642307620641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanP4_exact : (q11EdgeS001G016082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P00AtanP4 = N3.frac (43305520450829541688821915309605504400807737991966233358978728762437990067642307620641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b1f4cc22c5c9d3a
  have hBridge2 : q11EdgeS001G016082P00AtanP3 = N3.frac (16881360596532857012552894105626456856272436191837053048062514169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_502d1fc634011ccc
  have hBridge3 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge10 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16881360596532857012552894105626456856272436191837053048062514169 : Int) * (2565286145224796368489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43305520450829541688821915309605504400807737991966233358978728762437990067642307620641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P00AtanP3 * (q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (43305520450829541688821915309605504400807737991966233358978728762437990067642307620641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43305520450829541688821915309605504400807737991966233358978728762437990067642307620641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43305520450829541688821915309605504400807737991966233358978728762437990067642307620641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P00AtanP3 * (q11EdgeS001G016082P00AtanDown ^ 2)) = q11EdgeS001G016082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00AtanDown ^ 2) 3 q11EdgeS001G016082P00AtanP3 q11EdgeS001G016082P00AtanP4 q11EdgeS001G016082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1ead455b0942fe7 : q11EdgeS001G016082P00AtanP5 = N3.frac (111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanP5_exact : (q11EdgeS001G016082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P00AtanP5 = N3.frac (111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1ead455b0942fe7
  have hBridge2 : q11EdgeS001G016082P00AtanP4 = N3.frac (43305520450829541688821915309605504400807737991966233358978728762437990067642307620641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b1f4cc22c5c9d3a
  have hBridge3 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge10 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43305520450829541688821915309605504400807737991966233358978728762437990067642307620641 : Int) * (2565286145224796368489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P00AtanP4 * (q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P00AtanP4 * (q11EdgeS001G016082P00AtanDown ^ 2)) = q11EdgeS001G016082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00AtanDown ^ 2) 4 q11EdgeS001G016082P00AtanP4 q11EdgeS001G016082P00AtanP5 q11EdgeS001G016082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e6f68aac2fb3a7d7 : q11EdgeS001G016082P00AtanP6 = N3.frac (284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanP6_exact : (q11EdgeS001G016082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P00AtanP6 = N3.frac (284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e6f68aac2fb3a7d7
  have hBridge2 : q11EdgeS001G016082P00AtanP5 = N3.frac (111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1ead455b0942fe7
  have hBridge3 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50648653933 : Int) * (50648653933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2565286145224796368489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P00AtanDown ^ 2) = (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanDown) := pow_two q11EdgeS001G016082P00AtanDown
  have hBridge10 : (q11EdgeS001G016082P00AtanDown ^ 2) = N3.frac (2565286145224796368489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111091051624262100783907363775301784501365446568087787162509550559805518869764217912316515538280907058381449 : Int) * (2565286145224796368489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P00AtanP5 * (q11EdgeS001G016082P00AtanDown ^ 2)) = N3.frac (284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P00AtanP5 * (q11EdgeS001G016082P00AtanDown ^ 2)) = q11EdgeS001G016082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P00AtanDown ^ 2) 5 q11EdgeS001G016082P00AtanP5 q11EdgeS001G016082P00AtanP6 q11EdgeS001G016082P00AtanP5_exact hBridge19
def q11EdgeS001G016082P00AtanSeries : QI := ⟨((7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Rat) / (45045 * 2 ^ 520)), ((7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G016082P00AtanShifted : QI := ⟨((7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Rat) / (45045 * 2 ^ 520)), ((7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G016082P00AtanPositive : QI := ⟨((4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G016082P00AtanValue : QI := ⟨((1676495951423 : Rat) / 1099511627776), ((1676495951425 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bc7356bb0829be25 : q11EdgeS001G016082P00AtanSeries.lo = N3.frac (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab77a1022eeb6c49 : q11EdgeS001G016082P00AtanSeries.hi = N3.frac (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanSeries_exact : atser q11EdgeS001G016082P00AtanRatio = q11EdgeS001G016082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P00AtanRatio q11EdgeS001G016082P00AtanDown q11EdgeS001G016082P00AtanUp q11EdgeS001G016082P00AtanH0 q11EdgeS001G016082P00AtanP6 q11EdgeS001G016082P00AtanSeries
    q11EdgeS001G016082P00AtanDown_exact q11EdgeS001G016082P00AtanUp_exact q11EdgeS001G016082P00AtanH0_exact q11EdgeS001G016082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P00AtanDown = N3.frac (50648653933) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082P00AtanUp = N3.frac (25324326967) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082P00AtanH0 = N3.frac (8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_525bee62efcd7e26
  have hBridge7 : q11EdgeS001G016082P00AtanP6 = N3.frac (284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e6f68aac2fb3a7d7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (50648653933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50648653933 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (50648653933 : Int) * (8941175145211871387800918493405056521681053663266167196441188389800813060192161547494498006539772116016936513784737000317293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (452858485684177095884033158672012450558928398393570016799866579942278887487699488698278572754791288704824943853514628386491084352363369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanH0) = N3.frac (452858485684177095884033158672012450558928398393570016799866579942278887487699488698278572754791288704824943853514628386491084352363369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50648653933 : Int) * (284980335590172177966309344436793056483601823808801615602066516112330192104766025279249742095393225713442526213413182245325760561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14433870395016833957700489719603230310175270663459632988080360414220380454141703294304649873269073762712707536268445170283764353504108936413 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanP6) = N3.frac (14433870395016833957700489719603230310175270663459632988080360414220380454141703294304649873269073762712707536268445170283764353504108936413) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14433870395016833957700489719603230310175270663459632988080360414220380454141703294304649873269073762712707536268445170283764353504108936413 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14433870395016833957700489719603230310175270663459632988080360414220380454141703294304649873269073762712707536268445170283764353504108936413 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanP6) / (13 : Rat)) = N3.frac (14433870395016833957700489719603230310175270663459632988080360414220380454141703294304649873269073762712707536268445170283764353504108936413) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((452858485684177095884033158672012450558928398393570016799866579942278887487699488698278572754791288704824943853514628386491084352363369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14433870395016833957700489719603230310175270663459632988080360414220380454141703294304649873269073762712707536268445170283764353504108936413 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanH0) - ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanP6) / (13 : Rat))) = N3.frac (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((452858485684177095884033158672012450558928398393570016799866579942278887487699488698278572754791288704824943853514628386491084352363369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14433870395016833957700489719603230310175270663459632988080360414220380454141703294304649873269073762712707536268445170283764353504108936413 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7117140107677386957879570053445294602204649002119678777878305815115454155679911762949229248693251388922943057639434549677690511806060814875368183350980350741317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanH0) + ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanP6) / (13 : Rat))) = N3.frac (7117140107677386957879570053445294602204649002119678777878305815115454155679911762949229248693251388922943057639434549677690511806060814875368183350980350741317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25324326967 : Int) * 1099511627776 - (50648653933 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G016082P00AtanUp - q11EdgeS001G016082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7117140107677386957879570053445294602204649002119678777878305815115454155679911762949229248693251388922943057639434549677690511806060814875368183350980350741317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanH0) + ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P00AtanUp - q11EdgeS001G016082P00AtanDown)) = N3.frac (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P00AtanSeries.lo = N3.frac (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc7356bb0829be25
  have hBridge52 : q11EdgeS001G016082P00AtanSeries.hi = N3.frac (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab77a1022eeb6c49
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanH0) - ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanP6) / (13 : Rat))) = q11EdgeS001G016082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanH0) + ((q11EdgeS001G016082P00AtanDown * q11EdgeS001G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P00AtanUp - q11EdgeS001G016082P00AtanDown)) = q11EdgeS001G016082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aeeaba49dfc0a598 : q11EdgeS001G016082P00AtanShifted.lo = N3.frac (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6aa30039d51dd2a4 : q11EdgeS001G016082P00AtanShifted.hi = N3.frac (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanShifted_exact : atanS q11EdgeS001G016082P00AtanReduced = q11EdgeS001G016082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P00AtanReduced q11EdgeS001G016082P00AtanRatio q11EdgeS001G016082P00AtanIndex q11EdgeS001G016082P00AtanSeries q11EdgeS001G016082P00AtanShifted
    q11EdgeS001G016082P00AtanIndex_exact q11EdgeS001G016082P00AtanRatio_exact q11EdgeS001G016082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P00AtanSeries.lo = N3.frac (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc7356bb0829be25
  have hBridge5 : q11EdgeS001G016082P00AtanSeries.hi = N3.frac (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab77a1022eeb6c49
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P00AtanSeries.lo) = N3.frac (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P00AtanSeries.hi) = N3.frac (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P00AtanShifted.lo = N3.frac (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aeeaba49dfc0a598
  have hBridge17 : q11EdgeS001G016082P00AtanShifted.hi = N3.frac (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aa30039d51dd2a4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P00AtanSeries.lo) = q11EdgeS001G016082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P00AtanSeries.hi) = q11EdgeS001G016082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d547ec36e0e48436 : q11EdgeS001G016082P00AtanPositive.lo = N3.frac (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c00132e376c000d7 : q11EdgeS001G016082P00AtanPositive.hi = N3.frac (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P00AtanPositive_exact : atanP q11EdgeS001G016082P00AtanMagnitude = q11EdgeS001G016082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P00AtanMagnitude q11EdgeS001G016082P00AtanReduced q11EdgeS001G016082P00AtanShifted q11EdgeS001G016082P00AtanPositive
    q11EdgeS001G016082P00AtanReduced_exact q11EdgeS001G016082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P00AtanMagnitude = N3.frac (168409962118770672831) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (168409962118770672831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160652210700020672830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P00AtanShifted.lo = N3.frac (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aeeaba49dfc0a598
  have hBridge24 : q11EdgeS001G016082P00AtanShifted.hi = N3.frac (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aa30039d51dd2a4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7117140107818006121328553923507878649420682178362124381214649440605904880926236632924365591051570577335438053480328953790054273134386268939841724162602191719237 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P00AtanShifted.hi) = N3.frac (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7117140107677386857852848215978635275340255245269292728363680117340197548283014092401992701491247559391719435884753374078627285465735784808881213567505421399227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P00AtanShifted.lo) = N3.frac (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P00AtanPositive.lo = N3.frac (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d547ec36e0e48436
  have hBridge46 : q11EdgeS001G016082P00AtanPositive.hi = N3.frac (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c00132e376c000d7
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P00AtanShifted.hi) = q11EdgeS001G016082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P00AtanShifted.lo) = q11EdgeS001G016082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P00AtanValue_exact : atanI q11EdgeS001G016082P00AtanArgument = q11EdgeS001G016082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P00AtanArgument q11EdgeS001G016082P00AtanMagnitude q11EdgeS001G016082P00AtanPositive q11EdgeS001G016082P00AtanValue
    q11EdgeS001G016082P00AtanMagnitude_exact q11EdgeS001G016082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P00AtanArgument = N3.frac (168409962118770672831) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (168409962118770672831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168409962118770672831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P00AtanPositive.lo = N3.frac (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d547ec36e0e48436
  have hBridge10 : q11EdgeS001G016082P00AtanPositive.hi = N3.frac (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c00132e376c000d7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1676495951423 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1958211568582845886051283627938002773549658443577752995747138038652142758726560999098394793901951819154535509761970593209578133002865982781891215938634266560112748749737951232 rfl
  have hInt13 : (4496525921150282557813735992351875340925439591305784489487128123648162024874449550017029768201866154048719374494455702008303658011715968089983953931806168460516956938372561807 : Int) * 1099511627776 < ((1676495951423 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 990786030070788324643598969933981302682314375702444073098359154865664178454410307395943232274455236022698303968548274762625693419322167819852454566634571839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P00AtanPositive.lo) = N3.frac (1676495951423) 1099511627776 := root129_rdn_cert (1676495951423 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1676495951425 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1958213682507529184935941519557230299509870715317556644667674264850212976025361099183935834474293643699247970286692019229187205208792106893010624494172628665878453218101428223 rfl
  have hInt17 : (4496525921152964657427855860325788565348062772397653558520383197310025262504505102629714110992482982206399320728768973164305850862500720406586010634776956669885729307012187249 : Int) * 1099511627776 ≤ (1676495951425 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 990783916146105025758941078314753776722102103962640424177822928667593961155610207310402191702113411477985843443826848743016621213396043708733046011096209734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G016082P00AtanPositive.hi) = N3.frac (1676495951425) 1099511627776 := root129_rup_cert (1676495951425 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P00AtanValue.lo = N3.frac (1676495951423) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082P00AtanValue.hi = N3.frac (1676495951425) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676495951423 : Int) * 1099511627776 = (1676495951423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P00AtanPositive.lo) = q11EdgeS001G016082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676495951425 : Int) * 1099511627776 = (1676495951425 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P00AtanPositive.hi) = q11EdgeS001G016082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P00 : EV := ⟨⟨((-384403784781 : Rat) / 1099511627776), ((-192201892389 : Rat) / 549755813888)⟩, ⟨((1687250062733 : Rat) / 2199023255552), ((1687250062735 : Rat) / 2199023255552)⟩, ⟨((1676495951423 : Rat) / 1099511627776), ((1676495951425 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082P00AtU_exact : edge q11EdgeS001G016082P00U q11EdgeS001G016082Y = q11EdgeS001G016082P00 := by
  refine q11Edge082_exact q11EdgeS001G016082P00U q11EdgeS001G016082Y q11EdgeS001G016082P00LogArgument q11EdgeS001G016082P00AtanArgument q11EdgeS001G016082P00LogValue q11EdgeS001G016082P00AtanValue q11EdgeS001G016082P00
    q11EdgeS001G016082P00LogArgument_exact q11EdgeS001G016082P00AtanArgument_exact q11EdgeS001G016082P00LogValue_exact q11EdgeS001G016082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P00U = N3.frac (168409962118770672831) (78271896254945845000) := rfl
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
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (168409962118770672831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168409962118770672831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P00LogValue.lo = N3.frac (1687250062733) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082P00LogValue.hi = N3.frac (1687250062735) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1687250062733 : Int) * (2199023255552 : Int) = (1687250062733 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.lo) = N3.frac (1687250062733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1687250062735 : Int) * (2199023255552 : Int) = (1687250062735 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.hi) = N3.frac (1687250062735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P00AtanValue.lo = N3.frac (1676495951423) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082P00AtanValue.hi = N3.frac (1676495951425) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1687250062733 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511773192819 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.lo) - (1 : Rat)) = N3.frac (-511773192819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168409962118770672831 : Int) * (-511773192819 : Int) * (172121720120779408653355581440000 : Int) = (-86187704016050109325981727600589 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.lo) - (1 : Rat))) = N3.frac (-86187704016050109325981727600589) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1676495951423 : Int) * (1075760750754871304083472384 : Int) = (162572985571005116642265625 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P00AtanValue.lo) = N3.frac (162572985571005116642265625) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-86187704016050109325981727600589 : Int) * 1075760750754871304083472384 + (162572985571005116642265625 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (-60176026324689290663219227600589 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P00AtanValue.lo)) = N3.frac (-60176026324689290663219227600589) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1687250062735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511773192817 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.hi) - (1 : Rat)) = N3.frac (-511773192817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168409962118770672831 : Int) * (-511773192817 : Int) * (172121720120779408653355581440000 : Int) = (-86187704015713289401744186254927 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.hi) - (1 : Rat))) = N3.frac (-86187704015713289401744186254927) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1676495951425 : Int) * (1075760750754871304083472384 : Int) = (162572985571199060427734375 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P00AtanValue.hi) = N3.frac (162572985571199060427734375) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-86187704015713289401744186254927 : Int) * 1075760750754871304083472384 + (162572985571199060427734375 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (-60176026324321439733306686254927 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P00AtanValue.hi)) = N3.frac (-60176026324321439733306686254927) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-384403784781 : Int) * 172121720120779408653355581440000 ≤ (-60176026324689290663219227600589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93056455409976409861839898279936 rfl
  have hInt80 : (-60176026324689290663219227600589 : Int) * 1099511627776 < ((-384403784781 : Int)+1) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79065264710802998791515683160063 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P00AtanValue.lo))) = N3.frac (-384403784781) 1099511627776 := root129_rdn_cert (-384403784781 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-384403784778 : Int)-1) * 172121720120779408653355581440000 < (-60176026324321439733306686254927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153269389895471216840855831707647 rfl
  have hInt84 : (-60176026324321439733306686254927 : Int) * 1099511627776 ≤ (-384403784778 : Int) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18852330225308191812499749732352 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P00AtanValue.hi))) = N3.frac (-384403784778) 1099511627776 := root129_rup_cert (-384403784778 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P00.g.lo = N3.frac (-384403784781) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-384403784781 : Int) * 1099511627776 = (-384403784781 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P00AtanValue.lo))) = q11EdgeS001G016082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P00.g.hi = N3.frac (-192201892389) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-384403784778 : Int) * 549755813888 = (-192201892389 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P00AtanValue.hi))) = q11EdgeS001G016082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P00.l.lo = N3.frac (1687250062733) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1687250062733 : Int) * 2199023255552 = (1687250062733 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.lo) = q11EdgeS001G016082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P00.l.hi = N3.frac (1687250062735) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1687250062735 : Int) * 2199023255552 = (1687250062735 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P00LogValue.hi) = q11EdgeS001G016082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P00.a.lo = N3.frac (1676495951423) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1676495951423 : Int) * 1099511627776 = (1676495951423 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082P00AtanValue.lo = q11EdgeS001G016082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P00.a.hi = N3.frac (1676495951425) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1676495951425 : Int) * 1099511627776 = (1676495951425 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082P00AtanValue.hi = q11EdgeS001G016082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P00_exact : edge (q11EdgeS001G016082X - pinnedEdge 0) q11EdgeS001G016082Y = q11EdgeS001G016082P00 := by
  rw [q11EdgeS001G016082P00U_exact]
  exact q11EdgeS001G016082P00AtU_exact

end Li2Lean.P0.Q11Data
end
