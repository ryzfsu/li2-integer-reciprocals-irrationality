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
def q11EdgeS001G016082P08U : Rat := ((90138065863824827831 : Rat) / 78271896254945845000)
def q11EdgeS001G016082P08LogArgument : Rat := ((8185053624746340343333869707256792164561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082P08AtanArgument : Rat := ((90138065863824827831 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082P08U_exact : q11EdgeS001G016082X - pinnedEdge 8 = q11EdgeS001G016082P08U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (40 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (90138065863824827831 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 8) = N3.frac (90138065863824827831) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P08U = N3.frac (90138065863824827831) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (90138065863824827831 : Int) * 78271896254945845000 = (90138065863824827831 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 8) = q11EdgeS001G016082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P08LogArgument_exact : q11EdgeS001G016082P08U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P08LogArgument := by
  have hBridge1 : q11EdgeS001G016082P08U = N3.frac (90138065863824827831) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90138065863824827831 : Int) * (90138065863824827831 : Int) * (6126489743345005395941623882764025000000 : Int) = (8124870917671222705482307207256792164561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082P08U * q11EdgeS001G016082P08U) = N3.frac (8124870917671222705482307207256792164561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08U ^ 2) = (q11EdgeS001G016082P08U * q11EdgeS001G016082P08U) := pow_two q11EdgeS001G016082P08U
  have hBridge8 : (q11EdgeS001G016082P08U ^ 2) = N3.frac (8124870917671222705482307207256792164561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8124870917671222705482307207256792164561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (8185053624746340343333869707256792164561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P08U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (8185053624746340343333869707256792164561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P08LogArgument = N3.frac (8185053624746340343333869707256792164561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8185053624746340343333869707256792164561 : Int) * 6126489743345005395941623882764025000000 = (8185053624746340343333869707256792164561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082P08U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P08AtanArgument_exact : q11EdgeS001G016082P08U / q11EdgeS001G016082Y = q11EdgeS001G016082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P08U = N3.frac (90138065863824827831) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90138065863824827831 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (90138065863824827831 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P08U / q11EdgeS001G016082Y) = N3.frac (90138065863824827831) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P08AtanArgument = N3.frac (90138065863824827831) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (90138065863824827831 : Int) * 7757751418750000000 = (90138065863824827831 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082P08U / q11EdgeS001G016082Y) = q11EdgeS001G016082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P08LogK : Int := 1
def q11EdgeS001G016082P08LogDown : Rat := ((367239725005 : Rat) / 549755813888)
def q11EdgeS001G016082P08LogUp : Rat := ((734479450011 : Rat) / 1099511627776)
def q11EdgeS001G016082P08LogY : Rat := ((-182516088883 : Rat) / 916995538893)
theorem q11EdgeS001G016082P08LogK_exact : logRed q11EdgeS001G016082P08LogArgument = q11EdgeS001G016082P08LogK := by
  have hBridge1 : q11EdgeS001G016082P08LogArgument = N3.frac (8185053624746340343333869707256792164561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2433110042309910930772632148852690373041 : Int) * 8185053624746340343333869707256792164561 + (-3250660166835108774857504762385461086918 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P08LogArgument.num = (8185053624746340343333869707256792164561 : Int) ∧ q11EdgeS001G016082P08LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (2433110042309910930772632148852690373041) (-3250660166835108774857504762385461086918) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8185053624746340343333869707256792164561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8185053624746340343333869707256792164561 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8185053624746340343333869707256792164561 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8185053624746340343333869707256792164561 : Int) * 1 * (6126489743345005395941623882764025000000 : Int) = (8185053624746340343333869707256792164561 : Int) * 6126489743345005395941623882764025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P08LogArgument / pow2z (0 : Int)) = N3.frac (8185053624746340343333869707256792164561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt41 : (4 : Int) * 6126489743345005395941623882764025000000 < (8185053624746340343333869707256792164561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201900858999446235113590714276493682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G016082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8185053624746340343333869707256792164561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G016082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G016082P08LogDown_exact : rdn (q11EdgeS001G016082P08LogArgument / pow2z q11EdgeS001G016082P08LogK) = q11EdgeS001G016082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogArgument = N3.frac (8185053624746340343333869707256792164561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12252979486690010791883247765528050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8185053624746340343333869707256792164561 : Int) * 1 * (12252979486690010791883247765528050000000 : Int) = (8185053624746340343333869707256792164561 : Int) * 6126489743345005395941623882764025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P08LogArgument / pow2z q11EdgeS001G016082P08LogK) = N3.frac (8185053624746340343333869707256792164561) (12252979486690010791883247765528050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12252979486690010791883247765528050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734479450010 : Int) * 12252979486690010791883247765528050000000 ≤ (8185053624746340343333869707256792164561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10806504214549401501408551260807070446336 rfl
  have hInt18 : (8185053624746340343333869707256792164561 : Int) * 1099511627776 < ((734479450010 : Int)+1) * 12252979486690010791883247765528050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446475272140609290474696504720979553663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P08LogArgument / pow2z q11EdgeS001G016082P08LogK)) = N3.frac (734479450010) 1099511627776 := root129_rdn_cert (734479450010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P08LogDown = N3.frac (367239725005) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734479450010 : Int) * 549755813888 = (367239725005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P08LogArgument / pow2z q11EdgeS001G016082P08LogK)) = q11EdgeS001G016082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P08LogUp_exact : rup (q11EdgeS001G016082P08LogArgument / pow2z q11EdgeS001G016082P08LogK) = q11EdgeS001G016082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogArgument = N3.frac (8185053624746340343333869707256792164561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12252979486690010791883247765528050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8185053624746340343333869707256792164561 : Int) * 1 * (12252979486690010791883247765528050000000 : Int) = (8185053624746340343333869707256792164561 : Int) * 6126489743345005395941623882764025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P08LogArgument / pow2z q11EdgeS001G016082P08LogK) = N3.frac (8185053624746340343333869707256792164561) (12252979486690010791883247765528050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12252979486690010791883247765528050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734479450011 : Int)-1) * 12252979486690010791883247765528050000000 < (8185053624746340343333869707256792164561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10806504214549401501408551260807070446335 rfl
  have hInt18 : (8185053624746340343333869707256792164561 : Int) * 1099511627776 ≤ (734479450011 : Int) * 12252979486690010791883247765528050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1446475272140609290474696504720979553664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P08LogArgument / pow2z q11EdgeS001G016082P08LogK)) = N3.frac (734479450011) 1099511627776 := root129_rup_cert (734479450011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P08LogUp = N3.frac (734479450011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734479450011 : Int) * 1099511627776 = (734479450011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P08LogArgument / pow2z q11EdgeS001G016082P08LogK)) = q11EdgeS001G016082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P08LogY_exact : logCoordinate q11EdgeS001G016082P08LogDown = q11EdgeS001G016082P08LogY := by
  have hBridge1 : q11EdgeS001G016082P08LogDown = N3.frac (367239725005) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367239725005 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182516088883 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P08LogDown - (1 : Rat)) = N3.frac (-182516088883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367239725005 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916995538893 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P08LogDown + (1 : Rat)) = N3.frac (916995538893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182516088883 : Int) * 549755813888 * (916995538893 : Int) = (-182516088883 : Int) * 549755813888 * (916995538893 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P08LogDown - (1 : Rat)) / (q11EdgeS001G016082P08LogDown + (1 : Rat))) = N3.frac (-182516088883) (916995538893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P08LogDown = ((q11EdgeS001G016082P08LogDown - (1 : Rat)) / (q11EdgeS001G016082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P08LogDown = N3.frac (-182516088883) (916995538893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt23 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182516088883 : Int) * 916995538893 = (-182516088883 : Int) * 916995538893 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P08LogDown = q11EdgeS001G016082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P08LogH0 : Rat := ((7811771675561257116962615345686855702262510444934332385022745708858608003235164312889117644116290508149592036316645664188 : Rat) / 7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565)
def q11EdgeS001G016082P08LogH1 : Rat := ((3130072744252908239472877495833510165147020780668122366088137969458114302027109519633253284542207 : Rat) / 9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685)
def q11EdgeS001G016082P08LogH2 : Rat := ((2243744123380181608871478970457935935550473301691436393418163187635850208 : Rat) / 10900458654894868868833392749090240106636280254534311692389513121049420565)
def q11EdgeS001G016082P08LogH3 : Rat := ((382157528490466704707482058476716682378422365771 : Rat) / 2592628685784132391025066232139688831642365362537)
def q11EdgeS001G016082P08LogH4 : Rat := ((353685115042837875481820 : Rat) / 3083229667282099410773313)
def q11EdgeS001G016082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P08LogP1 : Rat := ((33312122701147156187689 : Rat) / 840880818349663475665449)
def q11EdgeS001G016082P08LogP2 : Rat := ((1109697518856283705362036362199553160195160721 : Rat) / 707080550668399743006836245129006044993372371601)
def q11EdgeS001G016082P08LogP3 : Rat := ((36966379909299082834249919826378481318404583274081239575928996563769 : Rat) / 594570472085174665572730513586740369452888013883689728675791624784513849)
def q11EdgeS001G016082P08LogP4 : Rat := ((1231428583355792129821411869185725025424233481677008490821842468616149481204944427021239841 : Rat) / 499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201)
def q11EdgeS001G016082P08LogP5 : Rat := ((41021500066447966103398897731493901743651277187937814895954668449385338872229071265970356296519282674231680517449 : Rat) / 420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249)
def q11EdgeS001G016082P08LogP6 : Rat := ((1366513243598630867631375477251139485093160626371294398681900205135387461739333298915044523579355574246389946797309142531844609683485361 : Rat) / 353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801)
theorem q11EdgeS001G016082P08LogH6_exact : hsum (q11EdgeS001G016082P08LogY ^ 2) 6 0 = q11EdgeS001G016082P08LogH6 := by
  have hBridge1 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt2 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge6 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge8 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P08LogH5_exact : hsum (q11EdgeS001G016082P08LogY ^ 2) 5 1 = q11EdgeS001G016082P08LogH5 := by
  have hBridge1 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt2 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge6 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge8 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33312122701147156187689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840880818349663475665449 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH6)) = q11EdgeS001G016082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 5 0 q11EdgeS001G016082P08LogH6 q11EdgeS001G016082P08LogH5 q11EdgeS001G016082P08LogH6_exact hBridge32
theorem q11EdgeS001G016082P08LogH4_exact : hsum (q11EdgeS001G016082P08LogY ^ 2) 4 2 = q11EdgeS001G016082P08LogH4 := by
  have hBridge1 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt2 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge6 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge8 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogH4 = N3.frac (353685115042837875481820) (3083229667282099410773313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9249689001846298232319939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33312122701147156187689 : Int) * (1 : Int) * (9249689001846298232319939 : Int) = (33312122701147156187689 : Int) * 840880818349663475665449 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH5) = N3.frac (33312122701147156187689) (9249689001846298232319939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9249689001846298232319939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3083229667282099410773313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9249689001846298232319939 + (33312122701147156187689 : Int) * 9) * (3083229667282099410773313 : Int) = (353685115042837875481820 : Int) * 9 * 9249689001846298232319939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH5)) = N3.frac (353685115042837875481820) (3083229667282099410773313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3083229667282099410773313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3083229667282099410773313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353685115042837875481820 : Int) * 3083229667282099410773313 = (353685115042837875481820 : Int) * 3083229667282099410773313 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH5)) = q11EdgeS001G016082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 4 1 q11EdgeS001G016082P08LogH5 q11EdgeS001G016082P08LogH4 q11EdgeS001G016082P08LogH5_exact hBridge32
theorem q11EdgeS001G016082P08LogH3_exact : hsum (q11EdgeS001G016082P08LogY ^ 2) 3 3 = q11EdgeS001G016082P08LogH3 := by
  have hBridge1 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt2 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge6 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge8 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogH3 = N3.frac (382157528490466704707482058476716682378422365771) (2592628685784132391025066232139688831642365362537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P08LogH4 = N3.frac (353685115042837875481820) (3083229667282099410773313) := rfl
  have hInt19 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3083229667282099410773313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2592628685784132391025066232139688831642365362537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33312122701147156187689 : Int) * (353685115042837875481820 : Int) * (2592628685784132391025066232139688831642365362537 : Int) = (11782001949876363132472596742475420715227313980 : Int) * 840880818349663475665449 * 3083229667282099410773313 := rfl
  have hBridge23 : ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH4) = N3.frac (11782001949876363132472596742475420715227313980) (2592628685784132391025066232139688831642365362537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2592628685784132391025066232139688831642365362537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2592628685784132391025066232139688831642365362537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2592628685784132391025066232139688831642365362537 + (11782001949876363132472596742475420715227313980 : Int) * 7) * (2592628685784132391025066232139688831642365362537 : Int) = (382157528490466704707482058476716682378422365771 : Int) * 7 * 2592628685784132391025066232139688831642365362537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH4)) = N3.frac (382157528490466704707482058476716682378422365771) (2592628685784132391025066232139688831642365362537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2592628685784132391025066232139688831642365362537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2592628685784132391025066232139688831642365362537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (382157528490466704707482058476716682378422365771 : Int) * 2592628685784132391025066232139688831642365362537 = (382157528490466704707482058476716682378422365771 : Int) * 2592628685784132391025066232139688831642365362537 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH4)) = q11EdgeS001G016082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 3 2 q11EdgeS001G016082P08LogH4 q11EdgeS001G016082P08LogH3 q11EdgeS001G016082P08LogH4_exact hBridge32
theorem q11EdgeS001G016082P08LogH2_exact : hsum (q11EdgeS001G016082P08LogY ^ 2) 2 4 = q11EdgeS001G016082P08LogH2 := by
  have hBridge1 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt2 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge6 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge8 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogH2 = N3.frac (2243744123380181608871478970457935935550473301691436393418163187635850208) (10900458654894868868833392749090240106636280254534311692389513121049420565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P08LogH3 = N3.frac (382157528490466704707482058476716682378422365771) (2592628685784132391025066232139688831642365362537) := rfl
  have hInt19 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2592628685784132391025066232139688831642365362537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2180091730978973773766678549818048021327256050906862338477902624209884113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33312122701147156187689 : Int) * (382157528490466704707482058476716682378422365771 : Int) * (2180091730978973773766678549818048021327256050906862338477902624209884113 : Int) = (12730478480241567020960084127977582844643450156914810988052112685193219 : Int) * 840880818349663475665449 * 2592628685784132391025066232139688831642365362537 := rfl
  have hBridge23 : ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH3) = N3.frac (12730478480241567020960084127977582844643450156914810988052112685193219) (2180091730978973773766678549818048021327256050906862338477902624209884113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2180091730978973773766678549818048021327256050906862338477902624209884113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10900458654894868868833392749090240106636280254534311692389513121049420565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2180091730978973773766678549818048021327256050906862338477902624209884113 + (12730478480241567020960084127977582844643450156914810988052112685193219 : Int) * 5) * (10900458654894868868833392749090240106636280254534311692389513121049420565 : Int) = (2243744123380181608871478970457935935550473301691436393418163187635850208 : Int) * 5 * 2180091730978973773766678549818048021327256050906862338477902624209884113 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH3)) = N3.frac (2243744123380181608871478970457935935550473301691436393418163187635850208) (10900458654894868868833392749090240106636280254534311692389513121049420565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10900458654894868868833392749090240106636280254534311692389513121049420565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10900458654894868868833392749090240106636280254534311692389513121049420565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2243744123380181608871478970457935935550473301691436393418163187635850208 : Int) * 10900458654894868868833392749090240106636280254534311692389513121049420565 = (2243744123380181608871478970457935935550473301691436393418163187635850208 : Int) * 10900458654894868868833392749090240106636280254534311692389513121049420565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH3)) = q11EdgeS001G016082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 2 3 q11EdgeS001G016082P08LogH3 q11EdgeS001G016082P08LogH2 q11EdgeS001G016082P08LogH3_exact hBridge32
theorem q11EdgeS001G016082P08LogH1_exact : hsum (q11EdgeS001G016082P08LogY ^ 2) 1 5 = q11EdgeS001G016082P08LogH1 := by
  have hBridge1 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt2 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge6 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge8 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogH1 = N3.frac (3130072744252908239472877495833510165147020780668122366088137969458114302027109519633253284542207) (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P08LogH2 = N3.frac (2243744123380181608871478970457935935550473301691436393418163187635850208) (10900458654894868868833392749090240106636280254534311692389513121049420565) := rfl
  have hInt19 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10900458654894868868833392749090240106636280254534311692389513121049420565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33312122701147156187689 : Int) * (2243744123380181608871478970457935935550473301691436393418163187635850208 : Int) * (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 : Int) = (74743879548018473457736522381173913391110319111381123235199249443640576701653743505393537689312 : Int) * 840880818349663475665449 * 10900458654894868868833392749090240106636280254534311692389513121049420565 := rfl
  have hBridge23 : ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH2) = N3.frac (74743879548018473457736522381173913391110319111381123235199249443640576701653743505393537689312) (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 + (74743879548018473457736522381173913391110319111381123235199249443640576701653743505393537689312 : Int) * 3) * (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 : Int) = (3130072744252908239472877495833510165147020780668122366088137969458114302027109519633253284542207 : Int) * 3 * 9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH2)) = N3.frac (3130072744252908239472877495833510165147020780668122366088137969458114302027109519633253284542207) (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3130072744252908239472877495833510165147020780668122366088137969458114302027109519633253284542207 : Int) * 9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 = (3130072744252908239472877495833510165147020780668122366088137969458114302027109519633253284542207 : Int) * 9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH2)) = q11EdgeS001G016082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 1 4 q11EdgeS001G016082P08LogH2 q11EdgeS001G016082P08LogH1 q11EdgeS001G016082P08LogH2_exact hBridge32
theorem q11EdgeS001G016082P08LogH0_exact : hsum (q11EdgeS001G016082P08LogY ^ 2) 0 6 = q11EdgeS001G016082P08LogH0 := by
  have hBridge1 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt2 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge6 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge8 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P08LogH0 = N3.frac (7811771675561257116962615345686855702262510444934332385022745708858608003235164312889117644116290508149592036316645664188) (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P08LogH1 = N3.frac (3130072744252908239472877495833510165147020780668122366088137969458114302027109519633253284542207) (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685) := rfl
  have hInt19 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33312122701147156187689 : Int) * (3130072744252908239472877495833510165147020780668122366088137969458114302027109519633253284542207 : Int) * (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 : Int) = (104269367320069281421647890963719472208110110287571365394689674936928978908960150964241218496118575848126875735734289623 : Int) * 840880818349663475665449 * 9165986594114669298045422920357008755267731384670223728558816160043421175976367328383579240558685 := rfl
  have hBridge23 : ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH1) = N3.frac (104269367320069281421647890963719472208110110287571365394689674936928978908960150964241218496118575848126875735734289623) (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 + (104269367320069281421647890963719472208110110287571365394689674936928978908960150964241218496118575848126875735734289623 : Int) * 1) * (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 : Int) = (7811771675561257116962615345686855702262510444934332385022745708858608003235164312889117644116290508149592036316645664188 : Int) * 1 * 7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH1)) = N3.frac (7811771675561257116962615345686855702262510444934332385022745708858608003235164312889117644116290508149592036316645664188) (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7811771675561257116962615345686855702262510444934332385022745708858608003235164312889117644116290508149592036316645664188 : Int) * 7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 = (7811771675561257116962615345686855702262510444934332385022745708858608003235164312889117644116290508149592036316645664188 : Int) * 7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P08LogY ^ 2) * q11EdgeS001G016082P08LogH1)) = q11EdgeS001G016082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 0 5 q11EdgeS001G016082P08LogH1 q11EdgeS001G016082P08LogH0 q11EdgeS001G016082P08LogH1_exact hBridge32
theorem q11EdgeS001G016082P08LogP0_exact : (q11EdgeS001G016082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P08LogP0 := by
  have hBridge1 : q11EdgeS001G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P08LogP1_exact : (q11EdgeS001G016082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P08LogP1 := by
  have hBridge1 : q11EdgeS001G016082P08LogP1 = N3.frac (33312122701147156187689) (840880818349663475665449) := rfl
  have hBridge2 : q11EdgeS001G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt4 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge8 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge10 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33312122701147156187689 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 1 * 840880818349663475665449 := rfl
  have hBridge15 : (q11EdgeS001G016082P08LogP0 * (q11EdgeS001G016082P08LogY ^ 2)) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33312122701147156187689 : Int) * 840880818349663475665449 = (33312122701147156187689 : Int) * 840880818349663475665449 := rfl
  have hBridge19 : (q11EdgeS001G016082P08LogP0 * (q11EdgeS001G016082P08LogY ^ 2)) = q11EdgeS001G016082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 0 q11EdgeS001G016082P08LogP0 q11EdgeS001G016082P08LogP1 q11EdgeS001G016082P08LogP0_exact hBridge19
theorem q11EdgeS001G016082P08LogP2_exact : (q11EdgeS001G016082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P08LogP2 := by
  have hBridge1 : q11EdgeS001G016082P08LogP2 = N3.frac (1109697518856283705362036362199553160195160721) (707080550668399743006836245129006044993372371601) := rfl
  have hBridge2 : q11EdgeS001G016082P08LogP1 = N3.frac (33312122701147156187689) (840880818349663475665449) := rfl
  have hBridge3 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt4 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge8 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge10 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge9.trans hBridge8
  have hInt11 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707080550668399743006836245129006044993372371601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33312122701147156187689 : Int) * (33312122701147156187689 : Int) * (707080550668399743006836245129006044993372371601 : Int) = (1109697518856283705362036362199553160195160721 : Int) * 840880818349663475665449 * 840880818349663475665449 := rfl
  have hBridge15 : (q11EdgeS001G016082P08LogP1 * (q11EdgeS001G016082P08LogY ^ 2)) = N3.frac (1109697518856283705362036362199553160195160721) (707080550668399743006836245129006044993372371601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707080550668399743006836245129006044993372371601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707080550668399743006836245129006044993372371601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1109697518856283705362036362199553160195160721 : Int) * 707080550668399743006836245129006044993372371601 = (1109697518856283705362036362199553160195160721 : Int) * 707080550668399743006836245129006044993372371601 := rfl
  have hBridge19 : (q11EdgeS001G016082P08LogP1 * (q11EdgeS001G016082P08LogY ^ 2)) = q11EdgeS001G016082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 1 q11EdgeS001G016082P08LogP1 q11EdgeS001G016082P08LogP2 q11EdgeS001G016082P08LogP1_exact hBridge19
theorem q11EdgeS001G016082P08LogP3_exact : (q11EdgeS001G016082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P08LogP3 := by
  have hBridge1 : q11EdgeS001G016082P08LogP3 = N3.frac (36966379909299082834249919826378481318404583274081239575928996563769) (594570472085174665572730513586740369452888013883689728675791624784513849) := rfl
  have hBridge2 : q11EdgeS001G016082P08LogP2 = N3.frac (1109697518856283705362036362199553160195160721) (707080550668399743006836245129006044993372371601) := rfl
  have hBridge3 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt4 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge8 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge10 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge9.trans hBridge8
  have hInt11 : (707080550668399743006836245129006044993372371601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594570472085174665572730513586740369452888013883689728675791624784513849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109697518856283705362036362199553160195160721 : Int) * (33312122701147156187689 : Int) * (594570472085174665572730513586740369452888013883689728675791624784513849 : Int) = (36966379909299082834249919826378481318404583274081239575928996563769 : Int) * 707080550668399743006836245129006044993372371601 * 840880818349663475665449 := rfl
  have hBridge15 : (q11EdgeS001G016082P08LogP2 * (q11EdgeS001G016082P08LogY ^ 2)) = N3.frac (36966379909299082834249919826378481318404583274081239575928996563769) (594570472085174665572730513586740369452888013883689728675791624784513849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594570472085174665572730513586740369452888013883689728675791624784513849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594570472085174665572730513586740369452888013883689728675791624784513849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36966379909299082834249919826378481318404583274081239575928996563769 : Int) * 594570472085174665572730513586740369452888013883689728675791624784513849 = (36966379909299082834249919826378481318404583274081239575928996563769 : Int) * 594570472085174665572730513586740369452888013883689728675791624784513849 := rfl
  have hBridge19 : (q11EdgeS001G016082P08LogP2 * (q11EdgeS001G016082P08LogY ^ 2)) = q11EdgeS001G016082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 2 q11EdgeS001G016082P08LogP2 q11EdgeS001G016082P08LogP3 q11EdgeS001G016082P08LogP2_exact hBridge19
theorem q11EdgeS001G016082P08LogP4_exact : (q11EdgeS001G016082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P08LogP4 := by
  have hBridge1 : q11EdgeS001G016082P08LogP4 = N3.frac (1231428583355792129821411869185725025424233481677008490821842468616149481204944427021239841) (499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201) := rfl
  have hBridge2 : q11EdgeS001G016082P08LogP3 = N3.frac (36966379909299082834249919826378481318404583274081239575928996563769) (594570472085174665572730513586740369452888013883689728675791624784513849) := rfl
  have hBridge3 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt4 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge8 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge10 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge9.trans hBridge8
  have hInt11 : (594570472085174665572730513586740369452888013883689728675791624784513849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36966379909299082834249919826378481318404583274081239575928996563769 : Int) * (33312122701147156187689 : Int) * (499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201 : Int) = (1231428583355792129821411869185725025424233481677008490821842468616149481204944427021239841 : Int) * 594570472085174665572730513586740369452888013883689728675791624784513849 * 840880818349663475665449 := rfl
  have hBridge15 : (q11EdgeS001G016082P08LogP3 * (q11EdgeS001G016082P08LogY ^ 2)) = N3.frac (1231428583355792129821411869185725025424233481677008490821842468616149481204944427021239841) (499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1231428583355792129821411869185725025424233481677008490821842468616149481204944427021239841 : Int) * 499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201 = (1231428583355792129821411869185725025424233481677008490821842468616149481204944427021239841 : Int) * 499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201 := rfl
  have hBridge19 : (q11EdgeS001G016082P08LogP3 * (q11EdgeS001G016082P08LogY ^ 2)) = q11EdgeS001G016082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 3 q11EdgeS001G016082P08LogP3 q11EdgeS001G016082P08LogP4 q11EdgeS001G016082P08LogP3_exact hBridge19
theorem q11EdgeS001G016082P08LogP5_exact : (q11EdgeS001G016082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P08LogP5 := by
  have hBridge1 : q11EdgeS001G016082P08LogP5 = N3.frac (41021500066447966103398897731493901743651277187937814895954668449385338872229071265970356296519282674231680517449) (420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249) := rfl
  have hBridge2 : q11EdgeS001G016082P08LogP4 = N3.frac (1231428583355792129821411869185725025424233481677008490821842468616149481204944427021239841) (499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201) := rfl
  have hBridge3 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt4 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge8 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge10 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge9.trans hBridge8
  have hInt11 : (499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1231428583355792129821411869185725025424233481677008490821842468616149481204944427021239841 : Int) * (33312122701147156187689 : Int) * (420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249 : Int) = (41021500066447966103398897731493901743651277187937814895954668449385338872229071265970356296519282674231680517449 : Int) * 499962905133527416257023068383109568469148984618375839739571790547822973235074581548195231303201 * 840880818349663475665449 := rfl
  have hBridge15 : (q11EdgeS001G016082P08LogP4 * (q11EdgeS001G016082P08LogY ^ 2)) = N3.frac (41021500066447966103398897731493901743651277187937814895954668449385338872229071265970356296519282674231680517449) (420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41021500066447966103398897731493901743651277187937814895954668449385338872229071265970356296519282674231680517449 : Int) * 420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249 = (41021500066447966103398897731493901743651277187937814895954668449385338872229071265970356296519282674231680517449 : Int) * 420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249 := rfl
  have hBridge19 : (q11EdgeS001G016082P08LogP4 * (q11EdgeS001G016082P08LogY ^ 2)) = q11EdgeS001G016082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 4 q11EdgeS001G016082P08LogP4 q11EdgeS001G016082P08LogP5 q11EdgeS001G016082P08LogP4_exact hBridge19
theorem q11EdgeS001G016082P08LogP6_exact : (q11EdgeS001G016082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P08LogP6 := by
  have hBridge1 : q11EdgeS001G016082P08LogP6 = N3.frac (1366513243598630867631375477251139485093160626371294398681900205135387461739333298915044523579355574246389946797309142531844609683485361) (353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801) := rfl
  have hBridge2 : q11EdgeS001G016082P08LogP5 = N3.frac (41021500066447966103398897731493901743651277187937814895954668449385338872229071265970356296519282674231680517449) (420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249) := rfl
  have hBridge3 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hInt4 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge8 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge10 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge9.trans hBridge8
  have hInt11 : (420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41021500066447966103398897731493901743651277187937814895954668449385338872229071265970356296519282674231680517449 : Int) * (33312122701147156187689 : Int) * (353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801 : Int) = (1366513243598630867631375477251139485093160626371294398681900205135387461739333298915044523579355574246389946797309142531844609683485361 : Int) * 420409216813155700120416406621261976184785472798914237434257601850273401326883863377720532306554832670989008758958802249 * 840880818349663475665449 := rfl
  have hBridge15 : (q11EdgeS001G016082P08LogP5 * (q11EdgeS001G016082P08LogY ^ 2)) = N3.frac (1366513243598630867631375477251139485093160626371294398681900205135387461739333298915044523579355574246389946797309142531844609683485361) (353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1366513243598630867631375477251139485093160626371294398681900205135387461739333298915044523579355574246389946797309142531844609683485361 : Int) * 353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801 = (1366513243598630867631375477251139485093160626371294398681900205135387461739333298915044523579355574246389946797309142531844609683485361 : Int) * 353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801 := rfl
  have hBridge19 : (q11EdgeS001G016082P08LogP5 * (q11EdgeS001G016082P08LogY ^ 2)) = q11EdgeS001G016082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08LogY ^ 2) 5 q11EdgeS001G016082P08LogP5 q11EdgeS001G016082P08LogP6 q11EdgeS001G016082P08LogP5_exact hBridge19
def q11EdgeS001G016082P08LogPositive : QI := ⟨((318515116233 : Rat) / 1099511627776), ((159257559879 : Rat) / 549755813888)⟩
theorem q11EdgeS001G016082P08LogPositive_exact : logPos q11EdgeS001G016082P08LogArgument q11EdgeS001G016082P08LogK = q11EdgeS001G016082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P08LogArgument q11EdgeS001G016082P08LogK q11EdgeS001G016082P08LogDown q11EdgeS001G016082P08LogUp q11EdgeS001G016082P08LogY q11EdgeS001G016082P08LogH0 q11EdgeS001G016082P08LogP6 q11EdgeS001G016082P08LogPositive
    q11EdgeS001G016082P08LogDown_exact q11EdgeS001G016082P08LogUp_exact q11EdgeS001G016082P08LogY_exact q11EdgeS001G016082P08LogH0_exact q11EdgeS001G016082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P08LogDown = N3.frac (367239725005) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G016082P08LogUp = N3.frac (734479450011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P08LogY = N3.frac (-182516088883) (916995538893) := rfl
  have hBridge7 : q11EdgeS001G016082P08LogH0 = N3.frac (7811771675561257116962615345686855702262510444934332385022745708858608003235164312889117644116290508149592036316645664188) (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565) := rfl
  have hBridge8 : q11EdgeS001G016082P08LogP6 = N3.frac (1366513243598630867631375477251139485093160626371294398681900205135387461739333298915044523579355574246389946797309142531844609683485361) (353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367239725005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367239725004 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916995538893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916995538892 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182516088883 : Int) * 1 < (0 : Int) * 916995538893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182516088882 rfl
  have hBridge16 : q11EdgeS001G016082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082P08LogY) = N3.frac (182516088883) (916995538893) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182516088883) (916995538893))
  have hInt18 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182516088883 : Int) * (7811771675561257116962615345686855702262510444934332385022745708858608003235164312889117644116290508149592036316645664188 : Int) * (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 : Int) = (-1425774013470440242870765029421521926038939740566350486683076833774744538798124401282379818456972440373680175960557863977353578022004 : Int) * 916995538893 * 7707502308241187835540967454723136230054400334646761019628056033921679024326204161924876425620171932301465160580911374565 := rfl
  have hBridge22 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0) = N3.frac (-1425774013470440242870765029421521926038939740566350486683076833774744538798124401282379818456972440373680175960557863977353578022004) (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1425774013470440242870765029421521926038939740566350486683076833774744538798124401282379818456972440373680175960557863977353578022004 : Int) * (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 : Int) = (-2851548026940880485741530058843043852077879481132700973366153667549489077596248802564759636913944880747360351921115727954707156044008 : Int) * 1 * 7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) = N3.frac (-2851548026940880485741530058843043852077879481132700973366153667549489077596248802564759636913944880747360351921115727954707156044008) (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324170803370727268186923520201428104923429649332162471806847017983315068915584077620618324846061086935325885571757449131052153906657281205918426733203695293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182516088883 : Int) * (1366513243598630867631375477251139485093160626371294398681900205135387461739333298915044523579355574246389946797309142531844609683485361 : Int) * (324170803370727268186923520201428104923429649332162471806847017983315068915584077620618324846061086935325885571757449131052153906657281205918426733203695293 : Int) = (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763 : Int) * 916995538893 * 353514046275587466231295787239567753402193376369519244824140390043378488725914702529748291410983793364234841126888597798979296747863531272794801 := rfl
  have hBridge32 : ((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) = N3.frac (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763) (324170803370727268186923520201428104923429649332162471806847017983315068915584077620618324846061086935325885571757449131052153906657281205918426733203695293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916995538893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182516088883 : Int) * (-182516088883 : Int) * (840880818349663475665449 : Int) = (33312122701147156187689 : Int) * 916995538893 * 916995538893 := rfl
  have hBridge37 : (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) = N3.frac (33312122701147156187689) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082P08LogY ^ 2) = (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogY) := pow_two q11EdgeS001G016082P08LogY
  have hBridge39 : (q11EdgeS001G016082P08LogY ^ 2) = N3.frac (33312122701147156187689) (840880818349663475665449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840880818349663475665449 - (33312122701147156187689 : Int) * 1) * (840880818349663475665449 : Int) = (807568695648516319477760 : Int) * 1 * 840880818349663475665449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2)) = N3.frac (807568695648516319477760) (840880818349663475665449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324170803370727268186923520201428104923429649332162471806847017983315068915584077620618324846061086935325885571757449131052153906657281205918426733203695293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840880818349663475665449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311328534475583268705504608483188913849522941652327399066648788715172170997137153880301931768400408320336118405469736468525271498916149042487426564824760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807568695648516319477760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763 : Int) * 840880818349663475665449 * (311328534475583268705504608483188913849522941652327399066648788715172170997137153880301931768400408320336118405469736468525271498916149042487426564824760320 : Int) = (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763 : Int) * 324170803370727268186923520201428104923429649332162471806847017983315068915584077620618324846061086935325885571757449131052153906657281205918426733203695293 * (807568695648516319477760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))) = N3.frac (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763) (311328534475583268705504608483188913849522941652327399066648788715172170997137153880301931768400408320336118405469736468525271498916149042487426564824760320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (311328534475583268705504608483188913849522941652327399066648788715172170997137153880301931768400408320336118405469736468525271498916149042487426564824760320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763 : Int) * (155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160 : Int) = (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763 : Int) * 1 * 311328534475583268705504608483188913849522941652327399066648788715172170997137153880301931768400408320336118405469736468525271498916149042487426564824760320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2)))) = N3.frac (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763) (155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G016082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G016082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G016082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734479450011 : Int) * 549755813888 - (367239725005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G016082P08LogUp - q11EdgeS001G016082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734479450010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367239725005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734479450010 : Int) = (1 : Int) * 1099511627776 * (367239725005 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082P08LogUp - q11EdgeS001G016082P08LogDown) / q11EdgeS001G016082P08LogDown) = N3.frac (1) (734479450010) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2851548026940880485741530058843043852077879481132700973366153667549489077596248802564759636913944880747360351921115727954707156044008 : Int) * 155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160 - (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763 : Int) * 7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545) * (1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760 : Int) = (-690846278952241317092994294002807153192747837386313336625491752871492787226323730827380340680670951470119776840828120583481475813370901891635891411999938017 : Int) * 7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 * 155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) = N3.frac (-690846278952241317092994294002807153192747837386313336625491752871492787226323730827380340680670951470119776840828120583481475813370901891635891411999938017) (1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-690846278952241317092994294002807153192747837386313336625491752871492787226323730827380340680670951470119776840828120583481475813370901891635891411999938017 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760) * (163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 : Int) = (47305531358300704059430587664039098673238137416211579151225026296753997684772908133019716419615044383935108638434070927641845170336888693674876937226772579895229229136367 : Int) * 1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) + ((q11EdgeS001G016082P08LogK : Rat) * L2.lo)) = N3.frac (47305531358300704059430587664039098673238137416211579151225026296753997684772908133019716419615044383935108638434070927641845170336888693674876937226772579895229229136367) (163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2851548026940880485741530058843043852077879481132700973366153667549489077596248802564759636913944880747360351921115727954707156044008 : Int) * 155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160 + (249410652628444342213715534285515518774294158418179122229585735883826311015459918161939873731512051293015613271535316643570666438935456645505341763 : Int) * 7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545) * (1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760 : Int) = (-690846273465206959267218765301065398911406424351841851425551063820606597782144888487262141117993729376854648394484628609704509654816240235055845210882419231 : Int) * 7067745232664669434270325709322416885393787257575366159990815393248010345067382041685441490094001192792095158660357606848305548456545 * 155664267237791634352752304241594456924761470826163699533324394357586085498568576940150965884200204160168059202734868234262635749458074521243713282412380160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) = N3.frac (-690846273465206959267218765301065398911406424351841851425551063820606597782144888487262141117993729376854648394484628609704509654816240235055845210882419231) (1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734479450010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (342461387923141595576055069331507805234475235817560138973313667586689388096850869268332124945240449152369730246016710115377798648807763946736169221307236352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-690846273465206959267218765301065398911406424351841851425551063820606597782144888487262141117993729376854648394484628609704509654816240235055845210882419231 : Int) * 734479450010 + (1 : Int) * 1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760) * (342461387923141595576055069331507805234475235817560138973313667586689388096850869268332124945240449152369730246016710115377798648807763946736169221307236352 : Int) = (-138169254692575127769515361388074708650713037325908422821130164494107075883734599452601728742735360071810861945052542393166253604413565390289716947935424211 : Int) * 1712306939615707977880275346657539026172376179087800694866568337933446940484254346341660624726202245761848651230083550576888993244038819733680846106536181760 * 734479450010 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) + ((q11EdgeS001G016082P08LogUp - q11EdgeS001G016082P08LogDown) / q11EdgeS001G016082P08LogDown)) = N3.frac (-138169254692575127769515361388074708650713037325908422821130164494107075883734599452601728742735360071810861945052542393166253604413565390289716947935424211) (342461387923141595576055069331507805234475235817560138973313667586689388096850869268332124945240449152369730246016710115377798648807763946736169221307236352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (342461387923141595576055069331507805234475235817560138973313667586689388096850869268332124945240449152369730246016710115377798648807763946736169221307236352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-138169254692575127769515361388074708650713037325908422821130164494107075883734599452601728742735360071810861945052542393166253604413565390289716947935424211 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 342461387923141595576055069331507805234475235817560138973313667586689388096850869268332124945240449152369730246016710115377798648807763946736169221307236352) * (163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 : Int) = (47305531881807410130056826868641275140853544034656857466388954002523079611358801945419117503320794416112759828265958255161458097061623809752700162779031622800434082776593 : Int) * 342461387923141595576055069331507805234475235817560138973313667586689388096850869268332124945240449152369730246016710115377798648807763946736169221307236352 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) + ((q11EdgeS001G016082P08LogUp - q11EdgeS001G016082P08LogDown) / q11EdgeS001G016082P08LogDown)) + ((q11EdgeS001G016082P08LogK : Rat) * L2.hi)) = N3.frac (47305531881807410130056826868641275140853544034656857466388954002523079611358801945419117503320794416112759828265958255161458097061623809752700162779031622800434082776593) (163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318515116233 : Int) * 163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 ≤ (47305531358300704059430587664039098673238137416211579151225026296753997684772908133019716419615044383935108638434070927641845170336888693674876937226772579895229229136367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10924690822070856568469682957025659639718448991330038383269983080378161387841073908159750770635776494189131140510021460125743758803682549169430710158501264380566848929792 rfl
  have hInt115 : (47305531358300704059430587664039098673238137416211579151225026296753997684772908133019716419615044383935108638434070927641845170336888693674876937226772579895229229136367 : Int) * 1099511627776 < ((318515116233 : Int)+1) * 163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152373624189497973719489925755889668021068769015547927054291847243169863789566605300754111908483547785772326229302328868023002087376167050066184648817498735619433151070207 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) + ((q11EdgeS001G016082P08LogK : Rat) * L2.lo))) = N3.frac (318515116233) 1099511627776 := root129_rdn_cert (318515116233 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318515119758 : Int)-1) * 163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 < (47305531881807410130056826868641275140853544034656857466388954002523079611358801945419117503320794416112759828265958255161458097061623809752700162779031622800434082776593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149373133419750009348095137063628463208453899440624732463128377970695672154331399488515317644750651650414975193103514692510301582169418264604042497452113953081295181447167 rfl
  have hInt119 : (47305531881807410130056826868641275140853544034656857466388954002523079611358801945419117503320794416112759828265958255161458097061623809752700162779031622800434082776593 : Int) * 1099511627776 ≤ (318515119758 : Int) * 163298315011568830287959608712915327660787218006877965437561830323548025177407679208913862679119324279961457369812350328148745846179849599235615358976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13925181591818820939864471649286864452333318566253232974433452352852353023076279720398545034368672629546482176708835635638444264010431334631572861523886046918704818552832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) + ((q11EdgeS001G016082P08LogUp - q11EdgeS001G016082P08LogDown) / q11EdgeS001G016082P08LogDown)) + ((q11EdgeS001G016082P08LogK : Rat) * L2.hi))) = N3.frac (318515119758) 1099511627776 := root129_rup_cert (318515119758 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082P08LogPositive.lo = N3.frac (318515116233) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G016082P08LogPositive.hi = N3.frac (159257559879) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318515116233 : Int) * 1099511627776 = (318515116233 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) + ((q11EdgeS001G016082P08LogK : Rat) * L2.lo))) = q11EdgeS001G016082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318515119758 : Int) * 549755813888 = (159257559879 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082P08LogY * q11EdgeS001G016082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P08LogY) * q11EdgeS001G016082P08LogP6) / ((1 : Rat) - (q11EdgeS001G016082P08LogY ^ 2))))) + ((q11EdgeS001G016082P08LogUp - q11EdgeS001G016082P08LogDown) / q11EdgeS001G016082P08LogDown)) + ((q11EdgeS001G016082P08LogK : Rat) * L2.hi))) = q11EdgeS001G016082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082P08LogValue : QI := ⟨((318515116233 : Rat) / 1099511627776), ((159257559879 : Rat) / 549755813888)⟩
theorem q11EdgeS001G016082P08LogValue_exact : logI q11EdgeS001G016082P08LogArgument = q11EdgeS001G016082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P08LogArgument q11EdgeS001G016082P08LogK q11EdgeS001G016082P08LogPositive q11EdgeS001G016082P08LogValue q11EdgeS001G016082P08LogK_exact q11EdgeS001G016082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P08LogArgument = N3.frac (8185053624746340343333869707256792164561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (8185053624746340343333869707256792164561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8185053624746340343333869707256792164560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P08LogPositive.lo = N3.frac (318515116233) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082P08LogPositive.hi = N3.frac (159257559879) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G016082P08LogValue.lo = N3.frac (318515116233) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082P08LogValue.hi = N3.frac (159257559879) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318515116233 : Int) * 1099511627776 = (318515116233 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082P08LogPositive.lo = q11EdgeS001G016082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159257559879 : Int) * 549755813888 = (159257559879 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G016082P08LogPositive.hi = q11EdgeS001G016082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P08AtanMagnitude : Rat := ((90138065863824827831 : Rat) / 7757751418750000000)
def q11EdgeS001G016082P08AtanReduced : Rat := ((7757751418750000000 : Rat) / 90138065863824827831)
def q11EdgeS001G016082P08AtanRatio : Rat := ((7757751418750000000 : Rat) / 90138065863824827831)
def q11EdgeS001G016082P08AtanDown : Rat := ((47314848663 : Rat) / 549755813888)
def q11EdgeS001G016082P08AtanUp : Rat := ((94629697327 : Rat) / 1099511627776)
def q11EdgeS001G016082P08AtanIndex : Nat := 0
theorem q11EdgeS001G016082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P08AtanArgument = q11EdgeS001G016082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P08AtanArgument = N3.frac (90138065863824827831) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (90138065863824827831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90138065863824827831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P08AtanMagnitude = N3.frac (90138065863824827831) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (90138065863824827831 : Int) * 7757751418750000000 = (90138065863824827831 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082P08AtanArgument = q11EdgeS001G016082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P08AtanMagnitude = q11EdgeS001G016082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P08AtanMagnitude = N3.frac (90138065863824827831) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (90138065863824827831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82380314445074827830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (90138065863824827831 : Int) = (7757751418750000000 : Int) * 1 * (90138065863824827831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P08AtanMagnitude) = N3.frac (7757751418750000000) (90138065863824827831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P08AtanReduced = N3.frac (7757751418750000000) (90138065863824827831) := rfl
  have hInt14 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 90138065863824827831 = (7757751418750000000 : Int) * 90138065863824827831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P08AtanMagnitude) = q11EdgeS001G016082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P08AtanIndex_exact : atIdx q11EdgeS001G016082P08AtanReduced = q11EdgeS001G016082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P08AtanReduced = N3.frac (7757751418750000000) (90138065863824827831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (90138065863824827831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90138065863824827830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7757751418750000000 : Int) * 8 < (1 : Int) * 90138065863824827831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28076054513824827830 rfl
  have hBridge13 : q11EdgeS001G016082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P08AtanIndex]
theorem q11EdgeS001G016082P08AtanRatio_exact : (q11EdgeS001G016082P08AtanReduced - (q11EdgeS001G016082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P08AtanReduced * ((q11EdgeS001G016082P08AtanIndex : Rat) / 4)) = q11EdgeS001G016082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P08AtanReduced = N3.frac (7757751418750000000) (90138065863824827831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 1 - (0 : Int) * 90138065863824827831) * (90138065863824827831 : Int) = (7757751418750000000 : Int) * 90138065863824827831 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P08AtanReduced - ((q11EdgeS001G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (7757751418750000000) (90138065863824827831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 90138065863824827831 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P08AtanReduced * ((q11EdgeS001G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P08AtanReduced * ((q11EdgeS001G016082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7757751418750000000 : Int) * 1 * (90138065863824827831 : Int) = (7757751418750000000 : Int) * 90138065863824827831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P08AtanReduced - ((q11EdgeS001G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P08AtanReduced * ((q11EdgeS001G016082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7757751418750000000) (90138065863824827831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P08AtanRatio = N3.frac (7757751418750000000) (90138065863824827831) := rfl
  have hInt35 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (90138065863824827831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7757751418750000000 : Int) * 90138065863824827831 = (7757751418750000000 : Int) * 90138065863824827831 := rfl
  have hBridge38 : ((q11EdgeS001G016082P08AtanReduced - ((q11EdgeS001G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P08AtanReduced * ((q11EdgeS001G016082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P08AtanDown_exact : rdn q11EdgeS001G016082P08AtanRatio = q11EdgeS001G016082P08AtanDown := by
  have hBridge1 : q11EdgeS001G016082P08AtanRatio = N3.frac (7757751418750000000) (90138065863824827831) := rfl
  have hInt2 : 0 < (90138065863824827831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94629697326 : Int) * 90138065863824827831 ≤ (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66589716868408920094 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 < ((94629697326 : Int)+1) * 90138065863824827831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23548348995415907736 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P08AtanRatio) = N3.frac (94629697326) 1099511627776 := root129_rdn_cert (94629697326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94629697326 : Int) * 549755813888 = (47314848663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P08AtanRatio) = q11EdgeS001G016082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P08AtanUp_exact : rup q11EdgeS001G016082P08AtanRatio = q11EdgeS001G016082P08AtanUp := by
  have hBridge1 : q11EdgeS001G016082P08AtanRatio = N3.frac (7757751418750000000) (90138065863824827831) := rfl
  have hInt2 : 0 < (90138065863824827831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94629697327 : Int)-1) * 90138065863824827831 < (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66589716868408920093 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 ≤ (94629697327 : Int) * 90138065863824827831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23548348995415907737 rfl
  have hBridge5 : (rup q11EdgeS001G016082P08AtanRatio) = N3.frac (94629697327) 1099511627776 := root129_rup_cert (94629697327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P08AtanUp = N3.frac (94629697327) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94629697327 : Int) * 1099511627776 = (94629697327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P08AtanRatio) = q11EdgeS001G016082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P08AtanH0 : Rat := ((968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G016082P08AtanH1 : Rat := ((3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G016082P08AtanH2 : Rat := ((2114555272125040073417603833291451910661874073706372104099416220590044493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G016082P08AtanH3 : Rat := ((999028734684663512895081300822424265056240611815 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G016082P08AtanH4 : Rat := ((3304397749804206894453863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G016082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P08AtanP1 : Rat := ((2238694904002592887569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G016082P08AtanP2 : Rat := ((5011754873207178584374737219817945474729761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G016082P08AtanP3 : Rat := ((11219790094759071749967272304858550615802284299102490600931241009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G016082P08AtanP4 : Rat := ((25117686909115902688685584804857640920938741446155028519933613626980212090635979117121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G016082P08AtanP5 : Rat := ((56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G016082P08AtanP6 : Rat := ((125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G016082P08AtanH6_exact : hsum (-q11EdgeS001G016082P08AtanDown ^ 2) 6 0 = q11EdgeS001G016082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge8 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (-2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P08AtanH5_exact : hsum (-q11EdgeS001G016082P08AtanDown ^ 2) 5 1 = q11EdgeS001G016082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge8 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (-2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2238694904002592887569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH6)) = q11EdgeS001G016082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P08AtanDown ^ 2) 5 0 q11EdgeS001G016082P08AtanH6 q11EdgeS001G016082P08AtanH5 q11EdgeS001G016082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7d219dc037da3ede : q11EdgeS001G016082P08AtanH4 = N3.frac (3304397749804206894453863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanH4_exact : hsum (-q11EdgeS001G016082P08AtanDown ^ 2) 4 2 = q11EdgeS001G016082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge8 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (-2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P08AtanH4 = N3.frac (3304397749804206894453863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d219dc037da3ede
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2238694904002592887569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2238694904002592887569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH5) = N3.frac (-2238694904002592887569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2238694904002592887569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304397749804206894453863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH5)) = N3.frac (3304397749804206894453863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304397749804206894453863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304397749804206894453863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH5)) = q11EdgeS001G016082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P08AtanDown ^ 2) 4 1 q11EdgeS001G016082P08AtanH5 q11EdgeS001G016082P08AtanH4 q11EdgeS001G016082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0acac1326a38487b : q11EdgeS001G016082P08AtanH3 = N3.frac (999028734684663512895081300822424265056240611815) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanH3_exact : hsum (-q11EdgeS001G016082P08AtanDown ^ 2) 3 3 = q11EdgeS001G016082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge8 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (-2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P08AtanH3 = N3.frac (999028734684663512895081300822424265056240611815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0acac1326a38487b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P08AtanH4 = N3.frac (3304397749804206894453863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d219dc037da3ede
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2238694904002592887569 : Int) * (3304397749804206894453863 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-821948711476034767136003095717187279601858783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH4) = N3.frac (-821948711476034767136003095717187279601858783) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-821948711476034767136003095717187279601858783 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999028734684663512895081300822424265056240611815 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH4)) = N3.frac (999028734684663512895081300822424265056240611815) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999028734684663512895081300822424265056240611815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999028734684663512895081300822424265056240611815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH4)) = q11EdgeS001G016082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P08AtanDown ^ 2) 3 2 q11EdgeS001G016082P08AtanH4 q11EdgeS001G016082P08AtanH3 q11EdgeS001G016082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dfc46aac66959350 : q11EdgeS001G016082P08AtanH2 = N3.frac (2114555272125040073417603833291451910661874073706372104099416220590044493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanH2_exact : hsum (-q11EdgeS001G016082P08AtanDown ^ 2) 2 4 = q11EdgeS001G016082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge8 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (-2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P08AtanH2 = N3.frac (2114555272125040073417603833291451910661874073706372104099416220590044493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfc46aac66959350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P08AtanH3 = N3.frac (999028734684663512895081300822424265056240611815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0acac1326a38487b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2238694904002592887569 : Int) * (999028734684663512895081300822424265056240611815 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2236520537290714622460194457974385738613497944421390978128248068027735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH3) = N3.frac (-2236520537290714622460194457974385738613497944421390978128248068027735) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2236520537290714622460194457974385738613497944421390978128248068027735 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2114555272125040073417603833291451910661874073706372104099416220590044493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH3)) = N3.frac (2114555272125040073417603833291451910661874073706372104099416220590044493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2114555272125040073417603833291451910661874073706372104099416220590044493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2114555272125040073417603833291451910661874073706372104099416220590044493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH3)) = q11EdgeS001G016082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P08AtanDown ^ 2) 2 3 q11EdgeS001G016082P08AtanH3 q11EdgeS001G016082P08AtanH2 q11EdgeS001G016082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0369a98c9e9c0c48 : q11EdgeS001G016082P08AtanH1 = N3.frac (3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanH1_exact : hsum (-q11EdgeS001G016082P08AtanDown ^ 2) 1 5 = q11EdgeS001G016082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge8 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (-2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P08AtanH1 = N3.frac (3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0369a98c9e9c0c48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P08AtanH2 = N3.frac (2114555272125040073417603833291451910661874073706372104099416220590044493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfc46aac66959350
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2238694904002592887569 : Int) * (2114555272125040073417603833291451910661874073706372104099416220590044493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4733844111938143267234831994100430291484908909909292093623077244394680229870888560211056607517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH2) = N3.frac (-4733844111938143267234831994100430291484908909909292093623077244394680229870888560211056607517) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4733844111938143267234831994100430291484908909909292093623077244394680229870888560211056607517 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH2)) = N3.frac (3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH2)) = q11EdgeS001G016082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P08AtanDown ^ 2) 1 4 q11EdgeS001G016082P08AtanH2 q11EdgeS001G016082P08AtanH1 q11EdgeS001G016082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5336a6ca316f2ca : q11EdgeS001G016082P08AtanH0 = N3.frac (968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanH0_exact : hsum (-q11EdgeS001G016082P08AtanDown ^ 2) 0 6 = q11EdgeS001G016082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge8 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (-2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P08AtanH0 = N3.frac (968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5336a6ca316f2ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P08AtanH1 = N3.frac (3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0369a98c9e9c0c48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2238694904002592887569 : Int) * (3198122720904616748800183616811751693977268871345706953522298811280701093785178786502337156234409 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2386540345888024052753063071474476812128409321499964710584272714346889360518726342302455489661262557584527669982053907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH1) = N3.frac (-2386540345888024052753063071474476812128409321499964710584272714346889360518726342302455489661262557584527669982053907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2386540345888024052753063071474476812128409321499964710584272714346889360518726342302455489661262557584527669982053907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH1)) = N3.frac (968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P08AtanDown ^ 2)) * q11EdgeS001G016082P08AtanH1)) = q11EdgeS001G016082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P08AtanDown ^ 2) 0 5 q11EdgeS001G016082P08AtanH1 q11EdgeS001G016082P08AtanH0 q11EdgeS001G016082P08AtanH1_exact hBridge33
theorem q11EdgeS001G016082P08AtanP0_exact : (q11EdgeS001G016082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_91d7f3da18c890c7 : q11EdgeS001G016082P08AtanP1 = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanP1_exact : (q11EdgeS001G016082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P08AtanP1 = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91d7f3da18c890c7
  have hBridge2 : q11EdgeS001G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge10 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2238694904002592887569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P08AtanP0 * (q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2238694904002592887569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2238694904002592887569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P08AtanP0 * (q11EdgeS001G016082P08AtanDown ^ 2)) = q11EdgeS001G016082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08AtanDown ^ 2) 0 q11EdgeS001G016082P08AtanP0 q11EdgeS001G016082P08AtanP1 q11EdgeS001G016082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aba9a879bf949d9f : q11EdgeS001G016082P08AtanP2 = N3.frac (5011754873207178584374737219817945474729761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanP2_exact : (q11EdgeS001G016082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P08AtanP2 = N3.frac (5011754873207178584374737219817945474729761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aba9a879bf949d9f
  have hBridge2 : q11EdgeS001G016082P08AtanP1 = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91d7f3da18c890c7
  have hBridge3 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge10 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2238694904002592887569 : Int) * (2238694904002592887569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5011754873207178584374737219817945474729761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P08AtanP1 * (q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (5011754873207178584374737219817945474729761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5011754873207178584374737219817945474729761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5011754873207178584374737219817945474729761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P08AtanP1 * (q11EdgeS001G016082P08AtanDown ^ 2)) = q11EdgeS001G016082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08AtanDown ^ 2) 1 q11EdgeS001G016082P08AtanP1 q11EdgeS001G016082P08AtanP2 q11EdgeS001G016082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04feaf99685f9018 : q11EdgeS001G016082P08AtanP3 = N3.frac (11219790094759071749967272304858550615802284299102490600931241009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanP3_exact : (q11EdgeS001G016082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P08AtanP3 = N3.frac (11219790094759071749967272304858550615802284299102490600931241009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04feaf99685f9018
  have hBridge2 : q11EdgeS001G016082P08AtanP2 = N3.frac (5011754873207178584374737219817945474729761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aba9a879bf949d9f
  have hBridge3 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge10 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5011754873207178584374737219817945474729761 : Int) * (2238694904002592887569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11219790094759071749967272304858550615802284299102490600931241009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P08AtanP2 * (q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (11219790094759071749967272304858550615802284299102490600931241009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11219790094759071749967272304858550615802284299102490600931241009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11219790094759071749967272304858550615802284299102490600931241009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P08AtanP2 * (q11EdgeS001G016082P08AtanDown ^ 2)) = q11EdgeS001G016082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08AtanDown ^ 2) 2 q11EdgeS001G016082P08AtanP2 q11EdgeS001G016082P08AtanP3 q11EdgeS001G016082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_712a9b4ed67eab7e : q11EdgeS001G016082P08AtanP4 = N3.frac (25117686909115902688685584804857640920938741446155028519933613626980212090635979117121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanP4_exact : (q11EdgeS001G016082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P08AtanP4 = N3.frac (25117686909115902688685584804857640920938741446155028519933613626980212090635979117121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_712a9b4ed67eab7e
  have hBridge2 : q11EdgeS001G016082P08AtanP3 = N3.frac (11219790094759071749967272304858550615802284299102490600931241009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04feaf99685f9018
  have hBridge3 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge10 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11219790094759071749967272304858550615802284299102490600931241009 : Int) * (2238694904002592887569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (25117686909115902688685584804857640920938741446155028519933613626980212090635979117121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P08AtanP3 * (q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (25117686909115902688685584804857640920938741446155028519933613626980212090635979117121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25117686909115902688685584804857640920938741446155028519933613626980212090635979117121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (25117686909115902688685584804857640920938741446155028519933613626980212090635979117121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P08AtanP3 * (q11EdgeS001G016082P08AtanDown ^ 2)) = q11EdgeS001G016082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08AtanDown ^ 2) 3 q11EdgeS001G016082P08AtanP3 q11EdgeS001G016082P08AtanP4 q11EdgeS001G016082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91012a8e2c96c6a9 : q11EdgeS001G016082P08AtanP5 = N3.frac (56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanP5_exact : (q11EdgeS001G016082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P08AtanP5 = N3.frac (56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91012a8e2c96c6a9
  have hBridge2 : q11EdgeS001G016082P08AtanP4 = N3.frac (25117686909115902688685584804857640920938741446155028519933613626980212090635979117121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_712a9b4ed67eab7e
  have hBridge3 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge10 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25117686909115902688685584804857640920938741446155028519933613626980212090635979117121 : Int) * (2238694904002592887569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P08AtanP4 * (q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P08AtanP4 * (q11EdgeS001G016082P08AtanDown ^ 2)) = q11EdgeS001G016082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08AtanDown ^ 2) 4 q11EdgeS001G016082P08AtanP4 q11EdgeS001G016082P08AtanP5 q11EdgeS001G016082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0d640211ea81698 : q11EdgeS001G016082P08AtanP6 = N3.frac (125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanP6_exact : (q11EdgeS001G016082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P08AtanP6 = N3.frac (125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c0d640211ea81698
  have hBridge2 : q11EdgeS001G016082P08AtanP5 = N3.frac (56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91012a8e2c96c6a9
  have hBridge3 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47314848663 : Int) * (47314848663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238694904002592887569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P08AtanDown ^ 2) = (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanDown) := pow_two q11EdgeS001G016082P08AtanDown
  have hBridge10 : (q11EdgeS001G016082P08AtanDown ^ 2) = N3.frac (2238694904002592887569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56230837683770409832668997817756341704957438039639420516056283701321734051624598563487995382940926635968849 : Int) * (2238694904002592887569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P08AtanP5 * (q11EdgeS001G016082P08AtanDown ^ 2)) = N3.frac (125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P08AtanP5 * (q11EdgeS001G016082P08AtanDown ^ 2)) = q11EdgeS001G016082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P08AtanDown ^ 2) 5 q11EdgeS001G016082P08AtanP5 q11EdgeS001G016082P08AtanP6 q11EdgeS001G016082P08AtanP5_exact hBridge19
def q11EdgeS001G016082P08AtanSeries : QI := ⟨((180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Rat) / (5005 * 2 ^ 507)), ((180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G016082P08AtanShifted : QI := ⟨((180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Rat) / (5005 * 2 ^ 507)), ((180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G016082P08AtanPositive : QI := ⟨((59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469 : Rat) / (95462799072265625 * 2 ^ 507)), ((59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G016082P08AtanValue : QI := ⟨((1632711743571 : Rat) / 1099511627776), ((1632711743573 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_713ad5d63cb25e7f : q11EdgeS001G016082P08AtanSeries.lo = N3.frac (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0228fb54bbfd5157 : q11EdgeS001G016082P08AtanSeries.hi = N3.frac (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanSeries_exact : atser q11EdgeS001G016082P08AtanRatio = q11EdgeS001G016082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P08AtanRatio q11EdgeS001G016082P08AtanDown q11EdgeS001G016082P08AtanUp q11EdgeS001G016082P08AtanH0 q11EdgeS001G016082P08AtanP6 q11EdgeS001G016082P08AtanSeries
    q11EdgeS001G016082P08AtanDown_exact q11EdgeS001G016082P08AtanUp_exact q11EdgeS001G016082P08AtanH0_exact q11EdgeS001G016082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P08AtanDown = N3.frac (47314848663) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G016082P08AtanUp = N3.frac (94629697327) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P08AtanH0 = N3.frac (968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5336a6ca316f2ca
  have hBridge7 : q11EdgeS001G016082P08AtanP6 = N3.frac (125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c0d640211ea81698
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (47314848663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47314848663 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (47314848663 : Int) * (968478892333271943737802484996064167345036366302768641187661676766267695089172543122945065030703058831890786011177892333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (45823432224058632977577975129774104228567502175846931095696360819040779216490027167756987154790408677122098098262999402107203000779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanH0) = N3.frac (45823432224058632977577975129774104228567502175846931095696360819040779216490027167756987154790408677122098098262999402107203000779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47314848663 : Int) * (125883689770453780238412283182103405703104236622114221113575321282025669988728756158218277154835264273490482282381240616843338081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5956167730629061820816737238161522710859268065089476691088935661310647717597882013382327067301620747795812811961751231056131310082259835703 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanP6) = N3.frac (5956167730629061820816737238161522710859268065089476691088935661310647717597882013382327067301620747795812811961751231056131310082259835703) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5956167730629061820816737238161522710859268065089476691088935661310647717597882013382327067301620747795812811961751231056131310082259835703 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5956167730629061820816737238161522710859268065089476691088935661310647717597882013382327067301620747795812811961751231056131310082259835703 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanP6) / (13 : Rat)) = N3.frac (5956167730629061820816737238161522710859268065089476691088935661310647717597882013382327067301620747795812811961751231056131310082259835703) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((45823432224058632977577975129774104228567502175846931095696360819040779216490027167756987154790408677122098098262999402107203000779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5956167730629061820816737238161522710859268065089476691088935661310647717597882013382327067301620747795812811961751231056131310082259835703 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanH0) - ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanP6) / (13 : Rat))) = N3.frac (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((45823432224058632977577975129774104228567502175846931095696360819040779216490027167756987154790408677122098098262999402107203000779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5956167730629061820816737238161522710859268065089476691088935661310647717597882013382327067301620747795812811961751231056131310082259835703 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180040673666835144420754627317916239594835807296556342600299134064100187628437384321145455088432262678668203760351546574184359530886491496012748186715106743 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanH0) + ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanP6) / (13 : Rat))) = N3.frac (180040673666835144420754627317916239594835807296556342600299134064100187628437384321145455088432262678668203760351546574184359530886491496012748186715106743) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94629697327 : Int) * 549755813888 - (47314848663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G016082P08AtanUp - q11EdgeS001G016082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((180040673666835144420754627317916239594835807296556342600299134064100187628437384321145455088432262678668203760351546574184359530886491496012748186715106743 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanH0) + ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P08AtanUp - q11EdgeS001G016082P08AtanDown)) = N3.frac (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P08AtanSeries.lo = N3.frac (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_713ad5d63cb25e7f
  have hBridge52 : q11EdgeS001G016082P08AtanSeries.hi = N3.frac (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0228fb54bbfd5157
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanH0) - ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanP6) / (13 : Rat))) = q11EdgeS001G016082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanH0) + ((q11EdgeS001G016082P08AtanDown * q11EdgeS001G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P08AtanUp - q11EdgeS001G016082P08AtanDown)) = q11EdgeS001G016082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85668667b6181119 : q11EdgeS001G016082P08AtanShifted.lo = N3.frac (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7ee7b39c40dda9f : q11EdgeS001G016082P08AtanShifted.hi = N3.frac (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanShifted_exact : atanS q11EdgeS001G016082P08AtanReduced = q11EdgeS001G016082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P08AtanReduced q11EdgeS001G016082P08AtanRatio q11EdgeS001G016082P08AtanIndex q11EdgeS001G016082P08AtanSeries q11EdgeS001G016082P08AtanShifted
    q11EdgeS001G016082P08AtanIndex_exact q11EdgeS001G016082P08AtanRatio_exact q11EdgeS001G016082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P08AtanSeries.lo = N3.frac (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_713ad5d63cb25e7f
  have hBridge5 : q11EdgeS001G016082P08AtanSeries.hi = N3.frac (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0228fb54bbfd5157
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P08AtanSeries.lo) = N3.frac (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P08AtanSeries.hi) = N3.frac (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P08AtanShifted.lo = N3.frac (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85668667b6181119
  have hBridge17 : q11EdgeS001G016082P08AtanShifted.hi = N3.frac (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7ee7b39c40dda9f
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P08AtanSeries.lo) = q11EdgeS001G016082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P08AtanSeries.hi) = q11EdgeS001G016082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c1208aa005af3356 : q11EdgeS001G016082P08AtanPositive.lo = N3.frac (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2115426bb19f9f0 : q11EdgeS001G016082P08AtanPositive.hi = N3.frac (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P08AtanPositive_exact : atanP q11EdgeS001G016082P08AtanMagnitude = q11EdgeS001G016082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P08AtanMagnitude q11EdgeS001G016082P08AtanReduced q11EdgeS001G016082P08AtanShifted q11EdgeS001G016082P08AtanPositive
    q11EdgeS001G016082P08AtanReduced_exact q11EdgeS001G016082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P08AtanMagnitude = N3.frac (90138065863824827831) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (90138065863824827831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82380314445074827830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P08AtanShifted.lo = N3.frac (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85668667b6181119
  have hBridge24 : q11EdgeS001G016082P08AtanShifted.hi = N3.frac (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7ee7b39c40dda9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (180040673668742413890277520520805020617188687833698888218467857283100441605845219471632872926408597156919275210016455484128529470778058527052157106143571383 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P08AtanShifted.hi) = N3.frac (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (180040673666830558171602042940314210707162422924068980963889015167048049147978175122402904719281958286826381512375743798319148982438578274903984846641615433 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P08AtanShifted.lo) = N3.frac (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P08AtanPositive.lo = N3.frac (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1208aa005af3356
  have hBridge46 : q11EdgeS001G016082P08AtanPositive.hi = N3.frac (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2115426bb19f9f0
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P08AtanShifted.hi) = q11EdgeS001G016082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P08AtanShifted.lo) = q11EdgeS001G016082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P08AtanValue_exact : atanI q11EdgeS001G016082P08AtanArgument = q11EdgeS001G016082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P08AtanArgument q11EdgeS001G016082P08AtanMagnitude q11EdgeS001G016082P08AtanPositive q11EdgeS001G016082P08AtanValue
    q11EdgeS001G016082P08AtanMagnitude_exact q11EdgeS001G016082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P08AtanArgument = N3.frac (90138065863824827831) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (90138065863824827831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90138065863824827831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P08AtanPositive.lo = N3.frac (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1208aa005af3356
  have hBridge10 : q11EdgeS001G016082P08AtanPositive.hi = N3.frac (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2115426bb19f9f0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1632711743571 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24749852158312068707172202576721523486501281155114837439626175983870836438403782293320112879074483170601380051405306917163306926753725319415265514337971749133473697234944 rfl
  have hInt13 : (59395241948044574197881279328622743477959051791995527479659505764840541379512810474171786322526250278665061230950045821906061449159949737925261209651809238977772812858469 : Int) * 1099511627776 < ((1632711743571 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15248487667176676555073926409172357755794357127222904922102030308417126576746110644157345158257426757475250451667051860671488896029859622557169252714828250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P08AtanPositive.lo) = N3.frac (1632711743571) 1099511627776 := root129_rdn_cert (1632711743571 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1632711743573 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24846032994033673683044393825441903717982622995896925625723398043314204858648471461556823100262925690138599786550842684641602846145669400640213526433543023354471207927807 rfl
  have hInt17 : (59395241948081039951992775345615383621316376662038482360544805255157648343462775441127266974072158108031649527027374463454124740994530744387451780019045110121655982787483 : Int) * 1099511627776 ≤ (1632711743573 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15152306831455071579201735160451977524313015286440816736004808248973758156501421475920634937068984237938030716521516093193192976637915541332221240619256976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G016082P08AtanPositive.hi) = N3.frac (1632711743573) 1099511627776 := root129_rup_cert (1632711743573 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P08AtanValue.lo = N3.frac (1632711743571) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082P08AtanValue.hi = N3.frac (1632711743573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632711743571 : Int) * 1099511627776 = (1632711743571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P08AtanPositive.lo) = q11EdgeS001G016082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632711743573 : Int) * 1099511627776 = (1632711743573 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P08AtanPositive.hi) = q11EdgeS001G016082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P08 : EV := ⟨⟨((-230243915325 : Rat) / 274877906944), ((-460487829635 : Rat) / 549755813888)⟩, ⟨((318515116233 : Rat) / 2199023255552), ((159257559879 : Rat) / 1099511627776)⟩, ⟨((1632711743571 : Rat) / 1099511627776), ((1632711743573 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082P08AtU_exact : edge q11EdgeS001G016082P08U q11EdgeS001G016082Y = q11EdgeS001G016082P08 := by
  refine q11Edge082_exact q11EdgeS001G016082P08U q11EdgeS001G016082Y q11EdgeS001G016082P08LogArgument q11EdgeS001G016082P08AtanArgument q11EdgeS001G016082P08LogValue q11EdgeS001G016082P08AtanValue q11EdgeS001G016082P08
    q11EdgeS001G016082P08LogArgument_exact q11EdgeS001G016082P08AtanArgument_exact q11EdgeS001G016082P08LogValue_exact q11EdgeS001G016082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P08U = N3.frac (90138065863824827831) (78271896254945845000) := rfl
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
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (90138065863824827831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90138065863824827831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P08LogValue.lo = N3.frac (318515116233) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082P08LogValue.hi = N3.frac (159257559879) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318515116233 : Int) * (2199023255552 : Int) = (318515116233 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.lo) = N3.frac (318515116233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159257559879 : Int) * (1099511627776 : Int) = (159257559879 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.hi) = N3.frac (159257559879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P08AtanValue.lo = N3.frac (1632711743571) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082P08AtanValue.hi = N3.frac (1632711743573) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318515116233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880508139319 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880508139319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (90138065863824827831 : Int) * (-1880508139319 : Int) * (172121720120779408653355581440000 : Int) = (-169505366519394697417029336587089 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.lo) - (1 : Rat))) = N3.frac (-169505366519394697417029336587089) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1632711743571 : Int) * (1075760750754871304083472384 : Int) = (158327148063721393016953125 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P08AtanValue.lo) = N3.frac (158327148063721393016953125) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169505366519394697417029336587089 : Int) * 1075760750754871304083472384 + (158327148063721393016953125 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (-144173022829199274534316836587089 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P08AtanValue.lo)) = N3.frac (-144173022829199274534316836587089) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159257559879 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940254067897 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940254067897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (90138065863824827831 : Int) * (-940254067897 : Int) * (86060860060389704326677790720000 : Int) = (-84752683100829007623523409241407 : Int) * 78271896254945845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.hi) - (1 : Rat))) = N3.frac (-84752683100829007623523409241407) (86060860060389704326677790720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1632711743573 : Int) * (1075760750754871304083472384 : Int) = (158327148063915336802421875 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P08AtanValue.hi) = N3.frac (158327148063915336802421875) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-84752683100829007623523409241407 : Int) * 1075760750754871304083472384 + (158327148063915336802421875 : Int) * 86060860060389704326677790720000) * (86060860060389704326677790720000 : Int) = (-72086511255715780679329659241407 : Int) * 86060860060389704326677790720000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P08AtanValue.hi)) = N3.frac (-72086511255715780679329659241407) (86060860060389704326677790720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-920975661300 : Int) * 172121720120779408653355581440000 ≤ (-144173022829199274534316836587089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9028590042089712756787496615936 rfl
  have hInt80 : (-144173022829199274534316836587089 : Int) * 1099511627776 < ((-920975661300 : Int)+1) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163093130078689695896568084824063 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P08AtanValue.lo))) = N3.frac (-920975661300) 1099511627776 := root129_rdn_cert (-920975661300 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86060860060389704326677790720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-920975659270 : Int)-1) * 86060860060389704326677790720000 < (-72086511255715780679329659241407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81677016702474752510953854599167 rfl
  have hInt84 : (-72086511255715780679329659241407 : Int) * 1099511627776 ≤ (-920975659270 : Int) * 86060860060389704326677790720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4383843357914951815723936120832 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P08AtanValue.hi))) = N3.frac (-920975659270) 1099511627776 := root129_rup_cert (-920975659270 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P08.g.lo = N3.frac (-230243915325) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-920975661300 : Int) * 274877906944 = (-230243915325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P08AtanValue.lo))) = q11EdgeS001G016082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P08.g.hi = N3.frac (-460487829635) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-920975659270 : Int) * 549755813888 = (-460487829635 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P08AtanValue.hi))) = q11EdgeS001G016082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P08.l.lo = N3.frac (318515116233) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318515116233 : Int) * 2199023255552 = (318515116233 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.lo) = q11EdgeS001G016082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P08.l.hi = N3.frac (159257559879) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159257559879 : Int) * 1099511627776 = (159257559879 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P08LogValue.hi) = q11EdgeS001G016082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P08.a.lo = N3.frac (1632711743571) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1632711743571 : Int) * 1099511627776 = (1632711743571 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082P08AtanValue.lo = q11EdgeS001G016082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P08.a.hi = N3.frac (1632711743573) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1632711743573 : Int) * 1099511627776 = (1632711743573 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082P08AtanValue.hi = q11EdgeS001G016082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P08_exact : edge (q11EdgeS001G016082X - pinnedEdge 8) q11EdgeS001G016082Y = q11EdgeS001G016082P08 := by
  rw [q11EdgeS001G016082P08U_exact]
  exact q11EdgeS001G016082P08AtU_exact

end Li2Lean.P0.Q11Data
end
