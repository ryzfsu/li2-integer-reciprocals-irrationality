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
def q11EdgeS001G016082E2U : Rat := ((31434143672615444081 : Rat) / 78271896254945845000)
def q11EdgeS001G016082E2LogArgument : Rat := ((1048288095505747196764413282280837934561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082E2AtanArgument : Rat := ((31434143672615444081 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082E2U_exact : q11EdgeS001G016082X - 2 = q11EdgeS001G016082E2U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 1 - (2 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (31434143672615444081 : Int) * 78271896254945845000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082X - (2 : Rat)) = N3.frac (31434143672615444081) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082E2U = N3.frac (31434143672615444081) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31434143672615444081 : Int) * 78271896254945845000 = (31434143672615444081 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X - (2 : Rat)) = q11EdgeS001G016082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082E2LogArgument_exact : q11EdgeS001G016082E2U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082E2LogArgument := by
  have hBridge1 : q11EdgeS001G016082E2U = N3.frac (31434143672615444081) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31434143672615444081 : Int) * (31434143672615444081 : Int) * (6126489743345005395941623882764025000000 : Int) = (988105388430629558912850782280837934561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082E2U * q11EdgeS001G016082E2U) = N3.frac (988105388430629558912850782280837934561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2U ^ 2) = (q11EdgeS001G016082E2U * q11EdgeS001G016082E2U) := pow_two q11EdgeS001G016082E2U
  have hBridge8 : (q11EdgeS001G016082E2U ^ 2) = N3.frac (988105388430629558912850782280837934561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((988105388430629558912850782280837934561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (1048288095505747196764413282280837934561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082E2U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (1048288095505747196764413282280837934561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082E2LogArgument = N3.frac (1048288095505747196764413282280837934561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1048288095505747196764413282280837934561 : Int) * 6126489743345005395941623882764025000000 = (1048288095505747196764413282280837934561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082E2U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082E2AtanArgument_exact : q11EdgeS001G016082E2U / q11EdgeS001G016082Y = q11EdgeS001G016082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G016082E2U = N3.frac (31434143672615444081) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31434143672615444081 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (31434143672615444081 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082E2U / q11EdgeS001G016082Y) = N3.frac (31434143672615444081) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082E2AtanArgument = N3.frac (31434143672615444081) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31434143672615444081 : Int) * 7757751418750000000 = (31434143672615444081 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082E2U / q11EdgeS001G016082Y) = q11EdgeS001G016082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082E2LogK : Int := -2
def q11EdgeS001G016082E2LogDown : Rat := ((752538565183 : Rat) / 1099511627776)
def q11EdgeS001G016082E2LogUp : Rat := ((11758415081 : Rat) / 17179869184)
def q11EdgeS001G016082E2LogY : Rat := ((-346973062593 : Rat) / 1852050192959)
theorem q11EdgeS001G016082E2LogK_exact : logRed q11EdgeS001G016082E2LogArgument = q11EdgeS001G016082E2LogK := by
  have hBridge1 : q11EdgeS001G016082E2LogArgument = N3.frac (1048288095505747196764413282280837934561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2316792258429307043214783611577793996959 : Int) * 1048288095505747196764413282280837934561 + (396420437479633918436450324102609621851 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082E2LogArgument.num = (1048288095505747196764413282280837934561 : Int) ∧ q11EdgeS001G016082E2LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (-2316792258429307043214783611577793996959) (396420437479633918436450324102609621851) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1048288095505747196764413282280837934561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1048288095505747196764413282280837934561 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1048288095505747196764413282280837934561 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (765811217918125674492702985345503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1048288095505747196764413282280837934561 : Int) * 8 * (765811217918125674492702985345503125000 : Int) = (1048288095505747196764413282280837934561 : Int) * 6126489743345005395941623882764025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G016082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1048288095505747196764413282280837934561) (765811217918125674492702985345503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (765811217918125674492702985345503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765811217918125674492702985345503124999 rfl
  have hInt42 : (4 : Int) * 765811217918125674492702985345503125000 < (1048288095505747196764413282280837934561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81619414844738892322427905460501303682 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G016082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G016082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1048288095505747196764413282280837934561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G016082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G016082E2LogDown_exact : rdn (q11EdgeS001G016082E2LogArgument / pow2z q11EdgeS001G016082E2LogK) = q11EdgeS001G016082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G016082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G016082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G016082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G016082E2LogArgument = N3.frac (1048288095505747196764413282280837934561) (6126489743345005395941623882764025000000) := rfl
  have hInt11 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1048288095505747196764413282280837934561 : Int) * 4 * (1531622435836251348985405970691006250000 : Int) = (1048288095505747196764413282280837934561 : Int) * 6126489743345005395941623882764025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082E2LogArgument / pow2z q11EdgeS001G016082E2LogK) = N3.frac (1048288095505747196764413282280837934561) (1531622435836251348985405970691006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1531622435836251348985405970691006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (752538565183 : Int) * 1531622435836251348985405970691006250000 ≤ (1048288095505747196764413282280837934561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1422979374763396399627900984929484216336 rfl
  have hInt19 : (1048288095505747196764413282280837934561 : Int) * 1099511627776 < ((752538565183 : Int)+1) * 1531622435836251348985405970691006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108643061072854949357504985761522033663 rfl
  have hBridge20 : (rdn (q11EdgeS001G016082E2LogArgument / pow2z q11EdgeS001G016082E2LogK)) = N3.frac (752538565183) 1099511627776 := root129_rdn_cert (752538565183 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G016082E2LogDown = N3.frac (752538565183) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (752538565183 : Int) * 1099511627776 = (752538565183 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G016082E2LogArgument / pow2z q11EdgeS001G016082E2LogK)) = q11EdgeS001G016082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G016082E2LogUp_exact : rup (q11EdgeS001G016082E2LogArgument / pow2z q11EdgeS001G016082E2LogK) = q11EdgeS001G016082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G016082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G016082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G016082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G016082E2LogArgument = N3.frac (1048288095505747196764413282280837934561) (6126489743345005395941623882764025000000) := rfl
  have hInt18 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1048288095505747196764413282280837934561 : Int) * 4 * (1531622435836251348985405970691006250000 : Int) = (1048288095505747196764413282280837934561 : Int) * 6126489743345005395941623882764025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G016082E2LogArgument / pow2z q11EdgeS001G016082E2LogK) = N3.frac (1048288095505747196764413282280837934561) (1531622435836251348985405970691006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1531622435836251348985405970691006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((752538565184 : Int)-1) * 1531622435836251348985405970691006250000 < (1048288095505747196764413282280837934561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1422979374763396399627900984929484216335 rfl
  have hInt26 : (1048288095505747196764413282280837934561 : Int) * 1099511627776 ≤ (752538565184 : Int) * 1531622435836251348985405970691006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108643061072854949357504985761522033664 rfl
  have hBridge27 : (rup (q11EdgeS001G016082E2LogArgument / pow2z q11EdgeS001G016082E2LogK)) = N3.frac (752538565184) 1099511627776 := root129_rup_cert (752538565184 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G016082E2LogUp = N3.frac (11758415081) (17179869184) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (752538565184 : Int) * 17179869184 = (11758415081 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G016082E2LogArgument / pow2z q11EdgeS001G016082E2LogK)) = q11EdgeS001G016082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G016082E2LogY_exact : logCoordinate q11EdgeS001G016082E2LogDown = q11EdgeS001G016082E2LogY := by
  have hBridge1 : q11EdgeS001G016082E2LogDown = N3.frac (752538565183) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752538565183 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346973062593 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082E2LogDown - (1 : Rat)) = N3.frac (-346973062593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752538565183 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852050192959 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082E2LogDown + (1 : Rat)) = N3.frac (1852050192959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346973062593 : Int) * 1099511627776 * (1852050192959 : Int) = (-346973062593 : Int) * 1099511627776 * (1852050192959 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082E2LogDown - (1 : Rat)) / (q11EdgeS001G016082E2LogDown + (1 : Rat))) = N3.frac (-346973062593) (1852050192959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082E2LogDown = ((q11EdgeS001G016082E2LogDown - (1 : Rat)) / (q11EdgeS001G016082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082E2LogDown = N3.frac (-346973062593) (1852050192959) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt23 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346973062593 : Int) * 1852050192959 = (-346973062593 : Int) * 1852050192959 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082E2LogDown = q11EdgeS001G016082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082E2LogH0 : Rat := ((184989992859973592467624606846795089691526198273389974857788022157011999686408215850247887353283068843275794962277758098440972 : Rat) / 182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385)
def q11EdgeS001G016082E2LogH1 : Rat := ((54445799541185566869378965529925985895545105092066867708024971935810682316252604353044478741000445089 : Rat) / 159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755)
def q11EdgeS001G016082E2LogH2 : Rat := ((3187564867030798611612741759720011636394163443986062986226424707313503425632 : Rat) / 15537360563797533857374941057320018467561027724973093829343184197272173302785)
def q11EdgeS001G016082E2LogH3 : Rat := ((133055155057768472990645512565407404779595819079735 : Rat) / 905944796706785851964765173369386685275580755659597)
def q11EdgeS001G016082E2LogH4 : Rat := ((38814501845120653527885332 : Rat) / 339578901806707444184392419)
def q11EdgeS001G016082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082E2LogP1 : Rat := ((120390306165165895883649 : Rat) / 3430089917239469133175681)
def q11EdgeS001G016082E2LogP2 : Rat := ((14493825818542381519673060176236381682545555201 : Rat) / 11765516840347868207334612641160866042540009813761)
def q11EdgeS001G016082E2LogP3 : Rat := ((1744916127798903511223299464430929897968973913418626446444767202808449 : Rat) / 40356780685188399629545301447584463552106565519410633322969309603304346241)
def q11EdgeS001G016082E2LogP4 : Rat := ((210070986858245735670381126715687855965746098667716976039003911961048618388370086641338150401 : Rat) / 138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121)
def q11EdgeS001G016082E2LogP5 : Rat := ((25290510424282745484156711510160345844701705849317041032217705191992777436090669567094465717859411005157589158693249 : Rat) / 474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401)
def q11EdgeS001G016082E2LogP6 : Rat := ((3044732293052719370939168287516901486471495930112636160837247279562914329280628046894336787502108208021214376997816311978560004032985785601 : Rat) / 1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081)
theorem q11EdgeS001G016082E2LogH6_exact : hsum (q11EdgeS001G016082E2LogY ^ 2) 6 0 = q11EdgeS001G016082E2LogH6 := by
  have hBridge1 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt2 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge6 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge8 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082E2LogH5_exact : hsum (q11EdgeS001G016082E2LogY ^ 2) 5 1 = q11EdgeS001G016082E2LogH5 := by
  have hBridge1 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt2 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge6 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge8 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120390306165165895883649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3430089917239469133175681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH6)) = q11EdgeS001G016082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 5 0 q11EdgeS001G016082E2LogH6 q11EdgeS001G016082E2LogH5 q11EdgeS001G016082E2LogH6_exact hBridge32
theorem q11EdgeS001G016082E2LogH4_exact : hsum (q11EdgeS001G016082E2LogY ^ 2) 4 2 = q11EdgeS001G016082E2LogH4 := by
  have hBridge1 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt2 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge6 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge8 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E2LogH4 = N3.frac (38814501845120653527885332) (339578901806707444184392419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37730989089634160464932491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120390306165165895883649 : Int) * (1 : Int) * (37730989089634160464932491 : Int) = (120390306165165895883649 : Int) * 3430089917239469133175681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH5) = N3.frac (120390306165165895883649) (37730989089634160464932491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37730989089634160464932491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339578901806707444184392419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37730989089634160464932491 + (120390306165165895883649 : Int) * 9) * (339578901806707444184392419 : Int) = (38814501845120653527885332 : Int) * 9 * 37730989089634160464932491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH5)) = N3.frac (38814501845120653527885332) (339578901806707444184392419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339578901806707444184392419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339578901806707444184392419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38814501845120653527885332 : Int) * 339578901806707444184392419 = (38814501845120653527885332 : Int) * 339578901806707444184392419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH5)) = q11EdgeS001G016082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 4 1 q11EdgeS001G016082E2LogH5 q11EdgeS001G016082E2LogH4 q11EdgeS001G016082E2LogH5_exact hBridge32
theorem q11EdgeS001G016082E2LogH3_exact : hsum (q11EdgeS001G016082E2LogY ^ 2) 3 3 = q11EdgeS001G016082E2LogH3 := by
  have hBridge1 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt2 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge6 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge8 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E2LogH3 = N3.frac (133055155057768472990645512565407404779595819079735) (905944796706785851964765173369386685275580755659597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E2LogH4 = N3.frac (38814501845120653527885332) (339578901806707444184392419) := rfl
  have hInt19 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339578901806707444184392419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129420685243826550280680739052769526467940107951371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120390306165165895883649 : Int) * (38814501845120653527885332 : Int) * (129420685243826550280680739052769526467940107951371 : Int) = (519209973420274672852110501805411187379387304052 : Int) * 3430089917239469133175681 * 339578901806707444184392419 := rfl
  have hBridge23 : ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH4) = N3.frac (519209973420274672852110501805411187379387304052) (129420685243826550280680739052769526467940107951371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129420685243826550280680739052769526467940107951371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (905944796706785851964765173369386685275580755659597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129420685243826550280680739052769526467940107951371 + (519209973420274672852110501805411187379387304052 : Int) * 7) * (905944796706785851964765173369386685275580755659597 : Int) = (133055155057768472990645512565407404779595819079735 : Int) * 7 * 129420685243826550280680739052769526467940107951371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH4)) = N3.frac (133055155057768472990645512565407404779595819079735) (905944796706785851964765173369386685275580755659597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (905944796706785851964765173369386685275580755659597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (905944796706785851964765173369386685275580755659597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133055155057768472990645512565407404779595819079735 : Int) * 905944796706785851964765173369386685275580755659597 = (133055155057768472990645512565407404779595819079735 : Int) * 905944796706785851964765173369386685275580755659597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH4)) = q11EdgeS001G016082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 3 2 q11EdgeS001G016082E2LogH4 q11EdgeS001G016082E2LogH3 q11EdgeS001G016082E2LogH4_exact hBridge32
theorem q11EdgeS001G016082E2LogH2_exact : hsum (q11EdgeS001G016082E2LogY ^ 2) 2 4 = q11EdgeS001G016082E2LogH2 := by
  have hBridge1 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt2 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge6 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge8 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E2LogH2 = N3.frac (3187564867030798611612741759720011636394163443986062986226424707313503425632) (15537360563797533857374941057320018467561027724973093829343184197272173302785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E2LogH3 = N3.frac (133055155057768472990645512565407404779595819079735) (905944796706785851964765173369386685275580755659597) := rfl
  have hInt19 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (905944796706785851964765173369386685275580755659597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3107472112759506771474988211464003693512205544994618765868636839454434660557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120390306165165895883649 : Int) * (133055155057768472990645512565407404779595819079735 : Int) * (3107472112759506771474988211464003693512205544994618765868636839454434660557 : Int) = (16018550854258368027550709651201588576391579798288844071557573571813753015 : Int) * 3430089917239469133175681 * 905944796706785851964765173369386685275580755659597 := rfl
  have hBridge23 : ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH3) = N3.frac (16018550854258368027550709651201588576391579798288844071557573571813753015) (3107472112759506771474988211464003693512205544994618765868636839454434660557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3107472112759506771474988211464003693512205544994618765868636839454434660557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15537360563797533857374941057320018467561027724973093829343184197272173302785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3107472112759506771474988211464003693512205544994618765868636839454434660557 + (16018550854258368027550709651201588576391579798288844071557573571813753015 : Int) * 5) * (15537360563797533857374941057320018467561027724973093829343184197272173302785 : Int) = (3187564867030798611612741759720011636394163443986062986226424707313503425632 : Int) * 5 * 3107472112759506771474988211464003693512205544994618765868636839454434660557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH3)) = N3.frac (3187564867030798611612741759720011636394163443986062986226424707313503425632) (15537360563797533857374941057320018467561027724973093829343184197272173302785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15537360563797533857374941057320018467561027724973093829343184197272173302785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15537360563797533857374941057320018467561027724973093829343184197272173302785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3187564867030798611612741759720011636394163443986062986226424707313503425632 : Int) * 15537360563797533857374941057320018467561027724973093829343184197272173302785 = (3187564867030798611612741759720011636394163443986062986226424707313503425632 : Int) * 15537360563797533857374941057320018467561027724973093829343184197272173302785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH3)) = q11EdgeS001G016082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 2 3 q11EdgeS001G016082E2LogH3 q11EdgeS001G016082E2LogH2 q11EdgeS001G016082E2LogH3_exact hBridge32
theorem q11EdgeS001G016082E2LogH1_exact : hsum (q11EdgeS001G016082E2LogY ^ 2) 1 5 = q11EdgeS001G016082E2LogH1 := by
  have hBridge1 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt2 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge6 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge8 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E2LogH1 = N3.frac (54445799541185566869378965529925985895545105092066867708024971935810682316252604353044478741000445089) (159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E2LogH2 = N3.frac (3187564867030798611612741759720011636394163443986062986226424707313503425632) (15537360563797533857374941057320018467561027724973093829343184197272173302785) := rfl
  have hInt19 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15537360563797533857374941057320018467561027724973093829343184197272173302785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53294543810396074379698507070754951724354887927449524338612832987128480926772324767649643113411571585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120390306165165895883649 : Int) * (3187564867030798611612741759720011636394163443986062986226424707313503425632 : Int) * (53294543810396074379698507070754951724354887927449524338612832987128480926772324767649643113411571585 : Int) = (383751910263164163226819486390344723730072388205781123137379649560733796493426528464945209196291168 : Int) * 3430089917239469133175681 * 15537360563797533857374941057320018467561027724973093829343184197272173302785 := rfl
  have hBridge23 : ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH2) = N3.frac (383751910263164163226819486390344723730072388205781123137379649560733796493426528464945209196291168) (53294543810396074379698507070754951724354887927449524338612832987128480926772324767649643113411571585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53294543810396074379698507070754951724354887927449524338612832987128480926772324767649643113411571585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53294543810396074379698507070754951724354887927449524338612832987128480926772324767649643113411571585 + (383751910263164163226819486390344723730072388205781123137379649560733796493426528464945209196291168 : Int) * 3) * (159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755 : Int) = (54445799541185566869378965529925985895545105092066867708024971935810682316252604353044478741000445089 : Int) * 3 * 53294543810396074379698507070754951724354887927449524338612832987128480926772324767649643113411571585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH2)) = N3.frac (54445799541185566869378965529925985895545105092066867708024971935810682316252604353044478741000445089) (159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54445799541185566869378965529925985895545105092066867708024971935810682316252604353044478741000445089 : Int) * 159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755 = (54445799541185566869378965529925985895545105092066867708024971935810682316252604353044478741000445089 : Int) * 159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH2)) = q11EdgeS001G016082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 1 4 q11EdgeS001G016082E2LogH2 q11EdgeS001G016082E2LogH1 q11EdgeS001G016082E2LogH2_exact hBridge32
theorem q11EdgeS001G016082E2LogH0_exact : hsum (q11EdgeS001G016082E2LogY ^ 2) 0 6 = q11EdgeS001G016082E2LogH0 := by
  have hBridge1 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt2 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge6 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge8 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E2LogH0 = N3.frac (184989992859973592467624606846795089691526198273389974857788022157011999686408215850247887353283068843275794962277758098440972) (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E2LogH1 = N3.frac (54445799541185566869378965529925985895545105092066867708024971935810682316252604353044478741000445089) (159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755) := rfl
  have hInt19 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120390306165165895883649 : Int) * (54445799541185566869378965529925985895545105092066867708024971935810682316252604353044478741000445089 : Int) * (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 : Int) = (2184915492056859752169825173981217171266862498194913227281154400445333052526350710930554963121774406810039845843113985816587 : Int) * 3430089917239469133175681 * 159883631431188223139095521212264855173064663782348573015838498961385442780316974302948929340234714755 := rfl
  have hBridge23 : ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH1) = N3.frac (2184915492056859752169825173981217171266862498194913227281154400445333052526350710930554963121774406810039845843113985816587) (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 + (2184915492056859752169825173981217171266862498194913227281154400445333052526350710930554963121774406810039845843113985816587 : Int) * 1) * (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 : Int) = (184989992859973592467624606846795089691526198273389974857788022157011999686408215850247887353283068843275794962277758098440972 : Int) * 1 * 182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH1)) = N3.frac (184989992859973592467624606846795089691526198273389974857788022157011999686408215850247887353283068843275794962277758098440972) (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184989992859973592467624606846795089691526198273389974857788022157011999686408215850247887353283068843275794962277758098440972 : Int) * 182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 = (184989992859973592467624606846795089691526198273389974857788022157011999686408215850247887353283068843275794962277758098440972 : Int) * 182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082E2LogY ^ 2) * q11EdgeS001G016082E2LogH1)) = q11EdgeS001G016082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 0 5 q11EdgeS001G016082E2LogH1 q11EdgeS001G016082E2LogH0 q11EdgeS001G016082E2LogH1_exact hBridge32
theorem q11EdgeS001G016082E2LogP0_exact : (q11EdgeS001G016082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082E2LogP0 := by
  have hBridge1 : q11EdgeS001G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082E2LogP1_exact : (q11EdgeS001G016082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082E2LogP1 := by
  have hBridge1 : q11EdgeS001G016082E2LogP1 = N3.frac (120390306165165895883649) (3430089917239469133175681) := rfl
  have hBridge2 : q11EdgeS001G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt4 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge8 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge10 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120390306165165895883649 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1 * 3430089917239469133175681 := rfl
  have hBridge15 : (q11EdgeS001G016082E2LogP0 * (q11EdgeS001G016082E2LogY ^ 2)) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120390306165165895883649 : Int) * 3430089917239469133175681 = (120390306165165895883649 : Int) * 3430089917239469133175681 := rfl
  have hBridge19 : (q11EdgeS001G016082E2LogP0 * (q11EdgeS001G016082E2LogY ^ 2)) = q11EdgeS001G016082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 0 q11EdgeS001G016082E2LogP0 q11EdgeS001G016082E2LogP1 q11EdgeS001G016082E2LogP0_exact hBridge19
theorem q11EdgeS001G016082E2LogP2_exact : (q11EdgeS001G016082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082E2LogP2 := by
  have hBridge1 : q11EdgeS001G016082E2LogP2 = N3.frac (14493825818542381519673060176236381682545555201) (11765516840347868207334612641160866042540009813761) := rfl
  have hBridge2 : q11EdgeS001G016082E2LogP1 = N3.frac (120390306165165895883649) (3430089917239469133175681) := rfl
  have hBridge3 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt4 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge8 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge10 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge9.trans hBridge8
  have hInt11 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11765516840347868207334612641160866042540009813761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120390306165165895883649 : Int) * (120390306165165895883649 : Int) * (11765516840347868207334612641160866042540009813761 : Int) = (14493825818542381519673060176236381682545555201 : Int) * 3430089917239469133175681 * 3430089917239469133175681 := rfl
  have hBridge15 : (q11EdgeS001G016082E2LogP1 * (q11EdgeS001G016082E2LogY ^ 2)) = N3.frac (14493825818542381519673060176236381682545555201) (11765516840347868207334612641160866042540009813761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11765516840347868207334612641160866042540009813761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11765516840347868207334612641160866042540009813761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14493825818542381519673060176236381682545555201 : Int) * 11765516840347868207334612641160866042540009813761 = (14493825818542381519673060176236381682545555201 : Int) * 11765516840347868207334612641160866042540009813761 := rfl
  have hBridge19 : (q11EdgeS001G016082E2LogP1 * (q11EdgeS001G016082E2LogY ^ 2)) = q11EdgeS001G016082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 1 q11EdgeS001G016082E2LogP1 q11EdgeS001G016082E2LogP2 q11EdgeS001G016082E2LogP1_exact hBridge19
theorem q11EdgeS001G016082E2LogP3_exact : (q11EdgeS001G016082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082E2LogP3 := by
  have hBridge1 : q11EdgeS001G016082E2LogP3 = N3.frac (1744916127798903511223299464430929897968973913418626446444767202808449) (40356780685188399629545301447584463552106565519410633322969309603304346241) := rfl
  have hBridge2 : q11EdgeS001G016082E2LogP2 = N3.frac (14493825818542381519673060176236381682545555201) (11765516840347868207334612641160866042540009813761) := rfl
  have hBridge3 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt4 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge8 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge10 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge9.trans hBridge8
  have hInt11 : (11765516840347868207334612641160866042540009813761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40356780685188399629545301447584463552106565519410633322969309603304346241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14493825818542381519673060176236381682545555201 : Int) * (120390306165165895883649 : Int) * (40356780685188399629545301447584463552106565519410633322969309603304346241 : Int) = (1744916127798903511223299464430929897968973913418626446444767202808449 : Int) * 11765516840347868207334612641160866042540009813761 * 3430089917239469133175681 := rfl
  have hBridge15 : (q11EdgeS001G016082E2LogP2 * (q11EdgeS001G016082E2LogY ^ 2)) = N3.frac (1744916127798903511223299464430929897968973913418626446444767202808449) (40356780685188399629545301447584463552106565519410633322969309603304346241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40356780685188399629545301447584463552106565519410633322969309603304346241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40356780685188399629545301447584463552106565519410633322969309603304346241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1744916127798903511223299464430929897968973913418626446444767202808449 : Int) * 40356780685188399629545301447584463552106565519410633322969309603304346241 = (1744916127798903511223299464430929897968973913418626446444767202808449 : Int) * 40356780685188399629545301447584463552106565519410633322969309603304346241 := rfl
  have hBridge19 : (q11EdgeS001G016082E2LogP2 * (q11EdgeS001G016082E2LogY ^ 2)) = q11EdgeS001G016082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 2 q11EdgeS001G016082E2LogP2 q11EdgeS001G016082E2LogP3 q11EdgeS001G016082E2LogP2_exact hBridge19
theorem q11EdgeS001G016082E2LogP4_exact : (q11EdgeS001G016082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082E2LogP4 := by
  have hBridge1 : q11EdgeS001G016082E2LogP4 = N3.frac (210070986858245735670381126715687855965746098667716976039003911961048618388370086641338150401) (138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121) := rfl
  have hBridge2 : q11EdgeS001G016082E2LogP3 = N3.frac (1744916127798903511223299464430929897968973913418626446444767202808449) (40356780685188399629545301447584463552106565519410633322969309603304346241) := rfl
  have hBridge3 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt4 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge8 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge10 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge9.trans hBridge8
  have hInt11 : (40356780685188399629545301447584463552106565519410633322969309603304346241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1744916127798903511223299464430929897968973913418626446444767202808449 : Int) * (120390306165165895883649 : Int) * (138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121 : Int) = (210070986858245735670381126715687855965746098667716976039003911961048618388370086641338150401 : Int) * 40356780685188399629545301447584463552106565519410633322969309603304346241 * 3430089917239469133175681 := rfl
  have hBridge15 : (q11EdgeS001G016082E2LogP3 * (q11EdgeS001G016082E2LogY ^ 2)) = N3.frac (210070986858245735670381126715687855965746098667716976039003911961048618388370086641338150401) (138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210070986858245735670381126715687855965746098667716976039003911961048618388370086641338150401 : Int) * 138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121 = (210070986858245735670381126715687855965746098667716976039003911961048618388370086641338150401 : Int) * 138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121 := rfl
  have hBridge19 : (q11EdgeS001G016082E2LogP3 * (q11EdgeS001G016082E2LogY ^ 2)) = q11EdgeS001G016082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 3 q11EdgeS001G016082E2LogP3 q11EdgeS001G016082E2LogP4 q11EdgeS001G016082E2LogP3_exact hBridge19
theorem q11EdgeS001G016082E2LogP5_exact : (q11EdgeS001G016082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082E2LogP5 := by
  have hBridge1 : q11EdgeS001G016082E2LogP5 = N3.frac (25290510424282745484156711510160345844701705849317041032217705191992777436090669567094465717859411005157589158693249) (474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401) := rfl
  have hBridge2 : q11EdgeS001G016082E2LogP4 = N3.frac (210070986858245735670381126715687855965746098667716976039003911961048618388370086641338150401) (138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121) := rfl
  have hBridge3 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt4 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge8 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge10 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge9.trans hBridge8
  have hInt11 : (138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210070986858245735670381126715687855965746098667716976039003911961048618388370086641338150401 : Int) * (120390306165165895883649 : Int) * (474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401 : Int) = (25290510424282745484156711510160345844701705849317041032217705191992777436090669567094465717859411005157589158693249 : Int) * 138427386520509284103113005378584290193129579032336426853539825940593456952655389006882189904965121 * 3430089917239469133175681 := rfl
  have hBridge15 : (q11EdgeS001G016082E2LogP4 * (q11EdgeS001G016082E2LogY ^ 2)) = N3.frac (25290510424282745484156711510160345844701705849317041032217705191992777436090669567094465717859411005157589158693249) (474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25290510424282745484156711510160345844701705849317041032217705191992777436090669567094465717859411005157589158693249 : Int) * 474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401 = (25290510424282745484156711510160345844701705849317041032217705191992777436090669567094465717859411005157589158693249 : Int) * 474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401 := rfl
  have hBridge19 : (q11EdgeS001G016082E2LogP4 * (q11EdgeS001G016082E2LogY ^ 2)) = q11EdgeS001G016082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 4 q11EdgeS001G016082E2LogP4 q11EdgeS001G016082E2LogP5 q11EdgeS001G016082E2LogP4_exact hBridge19
theorem q11EdgeS001G016082E2LogP6_exact : (q11EdgeS001G016082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082E2LogP6 := by
  have hBridge1 : q11EdgeS001G016082E2LogP6 = N3.frac (3044732293052719370939168287516901486471495930112636160837247279562914329280628046894336787502108208021214376997816311978560004032985785601) (1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081) := rfl
  have hBridge2 : q11EdgeS001G016082E2LogP5 = N3.frac (25290510424282745484156711510160345844701705849317041032217705191992777436090669567094465717859411005157589158693249) (474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401) := rfl
  have hBridge3 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hInt4 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge8 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge10 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge9.trans hBridge8
  have hInt11 : (474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25290510424282745484156711510160345844701705849317041032217705191992777436090669567094465717859411005157589158693249 : Int) * (120390306165165895883649 : Int) * (1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081 : Int) = (3044732293052719370939168287516901486471495930112636160837247279562914329280628046894336787502108208021214376997816311978560004032985785601 : Int) * 474818382773809695364817614734581487065608664351156004235082773393679653594498351011213850364055310224586376925804270422401 * 3430089917239469133175681 := rfl
  have hBridge15 : (q11EdgeS001G016082E2LogP5 * (q11EdgeS001G016082E2LogY ^ 2)) = N3.frac (3044732293052719370939168287516901486471495930112636160837247279562914329280628046894336787502108208021214376997816311978560004032985785601) (1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3044732293052719370939168287516901486471495930112636160837247279562914329280628046894336787502108208021214376997816311978560004032985785601 : Int) * 1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081 = (3044732293052719370939168287516901486471495930112636160837247279562914329280628046894336787502108208021214376997816311978560004032985785601 : Int) * 1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081 := rfl
  have hBridge19 : (q11EdgeS001G016082E2LogP5 * (q11EdgeS001G016082E2LogY ^ 2)) = q11EdgeS001G016082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2LogY ^ 2) 5 q11EdgeS001G016082E2LogP5 q11EdgeS001G016082E2LogP6 q11EdgeS001G016082E2LogP5_exact hBridge19
def q11EdgeS001G016082E2LogPositive : QI := ⟨((-1941147649435 : Rat) / 1099511627776), ((-485286911959 : Rat) / 274877906944)⟩
theorem q11EdgeS001G016082E2LogPositive_exact : logPos q11EdgeS001G016082E2LogArgument q11EdgeS001G016082E2LogK = q11EdgeS001G016082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082E2LogArgument q11EdgeS001G016082E2LogK q11EdgeS001G016082E2LogDown q11EdgeS001G016082E2LogUp q11EdgeS001G016082E2LogY q11EdgeS001G016082E2LogH0 q11EdgeS001G016082E2LogP6 q11EdgeS001G016082E2LogPositive
    q11EdgeS001G016082E2LogDown_exact q11EdgeS001G016082E2LogUp_exact q11EdgeS001G016082E2LogY_exact q11EdgeS001G016082E2LogH0_exact q11EdgeS001G016082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E2LogDown = N3.frac (752538565183) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082E2LogUp = N3.frac (11758415081) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G016082E2LogY = N3.frac (-346973062593) (1852050192959) := rfl
  have hBridge7 : q11EdgeS001G016082E2LogH0 = N3.frac (184989992859973592467624606846795089691526198273389974857788022157011999686408215850247887353283068843275794962277758098440972) (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385) := rfl
  have hBridge8 : q11EdgeS001G016082E2LogP6 = N3.frac (3044732293052719370939168287516901486471495930112636160837247279562914329280628046894336787502108208021214376997816311978560004032985785601) (1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752538565183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752538565182 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852050192959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852050192958 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346973062593 : Int) * 1 < (0 : Int) * 1852050192959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346973062592 rfl
  have hBridge16 : q11EdgeS001G016082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082E2LogY) = N3.frac (346973062593) (1852050192959) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346973062593) (1852050192959))
  have hInt18 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346973062593 : Int) * (184989992859973592467624606846795089691526198273389974857788022157011999686408215850247887353283068843275794962277758098440972 : Int) * (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 : Int) = (-64186544371682240383596186037480049016982968655212268272629979685410595441044214249557514933196699349805060512608234634542072033471760396 : Int) * 1852050192959 * 182805077367916732715454781672813872520259335775195061630506867756566666633881865139317332390161294436465755116434644112624385 := rfl
  have hBridge22 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0) = N3.frac (-64186544371682240383596186037480049016982968655212268272629979685410595441044214249557514933196699349805060512608234634542072033471760396) (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64186544371682240383596186037480049016982968655212268272629979685410595441044214249557514933196699349805060512608234634542072033471760396 : Int) * (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 : Int) = (-128373088743364480767192372074960098033965937310424536545259959370821190882088428499115029866393398699610121025216469269084144066943520792 : Int) * 1 * 338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) = N3.frac (-128373088743364480767192372074960098033965937310424536545259959370821190882088428499115029866393398699610121025216469269084144066943520792) (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3016378119702325802086332573812345424068212682839176326824453585969244993483276256187757410784949985270250174385381540735616235205401603167999280588309411599679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346973062593 : Int) * (3044732293052719370939168287516901486471495930112636160837247279562914329280628046894336787502108208021214376997816311978560004032985785601 : Int) * (3016378119702325802086332573812345424068212682839176326824453585969244993483276256187757410784949985270250174385381540735616235205401603167999280588309411599679 : Int) = (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393 : Int) * 1852050192959 * 1628669747272395474286425448005171243993614974258375588619399250321851489230385111515281270974213017659933856938098021013018114281169131280410830081 := rfl
  have hBridge32 : ((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) = N3.frac (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393) (3016378119702325802086332573812345424068212682839176326824453585969244993483276256187757410784949985270250174385381540735616235205401603167999280588309411599679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852050192959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346973062593 : Int) * (-346973062593 : Int) * (3430089917239469133175681 : Int) = (120390306165165895883649 : Int) * 1852050192959 * 1852050192959 := rfl
  have hBridge37 : (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) = N3.frac (120390306165165895883649) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082E2LogY ^ 2) = (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogY) := pow_two q11EdgeS001G016082E2LogY
  have hBridge39 : (q11EdgeS001G016082E2LogY ^ 2) = N3.frac (120390306165165895883649) (3430089917239469133175681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3430089917239469133175681 - (120390306165165895883649 : Int) * 1) * (3430089917239469133175681 : Int) = (3309699611074303237292032 : Int) * 1 * 3430089917239469133175681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2)) = N3.frac (3309699611074303237292032) (3430089917239469133175681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3016378119702325802086332573812345424068212682839176326824453585969244993483276256187757410784949985270250174385381540735616235205401603167999280588309411599679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3430089917239469133175681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2910508392055906819076241728803095011047442640686333934610957795959580904041895137439784781458721939673108852393377203100696817774298568513974609162612808613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3309699611074303237292032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393 : Int) * 3430089917239469133175681 * (2910508392055906819076241728803095011047442640686333934610957795959580904041895137439784781458721939673108852393377203100696817774298568513974609162612808613888 : Int) = (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393 : Int) * 3016378119702325802086332573812345424068212682839176326824453585969244993483276256187757410784949985270250174385381540735616235205401603167999280588309411599679 * (3309699611074303237292032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))) = N3.frac (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393) (2910508392055906819076241728803095011047442640686333934610957795959580904041895137439784781458721939673108852393377203100696817774298568513974609162612808613888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2910508392055906819076241728803095011047442640686333934610957795959580904041895137439784781458721939673108852393377203100696817774298568513974609162612808613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393 : Int) * (1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944 : Int) = (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393 : Int) * 1 * 2910508392055906819076241728803095011047442640686333934610957795959580904041895137439784781458721939673108852393377203100696817774298568513974609162612808613888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2)))) = N3.frac (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393) (1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G016082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G016082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G016082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G016082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((11758415081 : Int) * 1099511627776 - (752538565183 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G016082E2LogUp - q11EdgeS001G016082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752538565183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752538565183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752538565183 : Int) = (1 : Int) * 1099511627776 * (752538565183 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082E2LogUp - q11EdgeS001G016082E2LogDown) / q11EdgeS001G016082E2LogDown) = N3.frac (1) (752538565183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128373088743364480767192372074960098033965937310424536545259959370821190882088428499115029866393398699610121025216469269084144066943520792 : Int) * 1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944 - (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393 : Int) * 338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215) * (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) = (-212438181349889652521680636907765531015596350921751417170517301635979810241342123131586846554537202086941635006552038655175470726709986945732371609835821666470977 : Int) * 338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 * 1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) = N3.frac (-212438181349889652521680636907765531015596350921751417170517301635979810241342123131586846554537202086941635006552038655175470726709986945732371609835821666470977) (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-212438181349889652521680636907765531015596350921751417170517301635979810241342123131586846554537202086941635006552038655175470726709986945732371609835821666470977 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440) * (53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 : Int) = (-94331864875840203374400729758808546616088915595583263239603102558063387936740178075404373464815429886910039347149761469970442946213995125855796777933542187569057547331076599409 : Int) * 560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) + ((q11EdgeS001G016082E2LogK : Rat) * L2.hi)) = N3.frac (-94331864875840203374400729758808546616088915595583263239603102558063387936740178075404373464815429886910039347149761469970442946213995125855796777933542187569057547331076599409) (53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128373088743364480767192372074960098033965937310424536545259959370821190882088428499115029866393398699610121025216469269084144066943520792 : Int) * 1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944 + (1056440088496309617341739623419962480010889100069316460174417415617602043254983967977420057427191531381203880701934818640453315953343509424015051123393 : Int) * 338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215) * (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) = (-212438180536430784379522231554626020982225241313366810117143627301678400215788549825249191211923757868004155843025050514685660373560933661657869353344232301458367 : Int) * 338564178813135108661502856438574149405638330459171185738644141589523990378628335338483480870731366034189614929388424140898485567138705215 * 1455254196027953409538120864401547505523721320343166967305478897979790452020947568719892390729360969836554426196688601550348408887149284256987304581306404306944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) = N3.frac (-212438180536430784379522231554626020982225241313366810117143627301678400215788549825249191211923757868004155843025050514685660373560933661657869353344232301458367) (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752538565183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-212438180536430784379522231554626020982225241313366810117143627301678400215788549825249191211923757868004155843025050514685660373560933661657869353344232301458367 : Int) * 752538565183 + (1 : Int) * 560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440) * (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) = (-212438180535686273876815281724517573697686740703027874069872622677799734901735942339868774004823491556029227038817306712325567378506272085175673512732796961354687 : Int) * 560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 * 752538565183 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) + ((q11EdgeS001G016082E2LogUp - q11EdgeS001G016082E2LogDown) / q11EdgeS001G016082E2LogDown)) = N3.frac (-212438180535686273876815281724517573697686740703027874069872622677799734901735942339868774004823491556029227038817306712325567378506272085175673512732796961354687) (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-212438180535686273876815281724517573697686740703027874069872622677799734901735942339868774004823491556029227038817306712325567378506272085175673512732796961354687 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440) * (53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 : Int) = (-94331864798191718319813756481317026550470976287005464903583782606543964079582337390212025824036903565610798747651361745999643475658197064127274823211506812546725334451170333071 : Int) * 560272865470762062672176532794595789626632708332119282412609375722219324028064813957158570430803973387073454085725111596884137421552474438940112263802965658173440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) + ((q11EdgeS001G016082E2LogUp - q11EdgeS001G016082E2LogDown) / q11EdgeS001G016082E2LogDown)) + ((q11EdgeS001G016082E2LogK : Rat) * L2.lo)) = N3.frac (-94331864798191718319813756481317026550470976287005464903583782606543964079582337390212025824036903565610798747651361745999643475658197064127274823211506812546725334451170333071) (53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1941147649435 : Int) * 53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 ≤ (-94331864875840203374400729758808546616088915595583263239603102558063387936740178075404373464815429886910039347149761469970442946213995125855796777933542187569057547331076599409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52173413279109794384570495097222101383805703160761767701229914589584931209756805742895416104158954041203753782319429703047055172752223991194900927980936363789803793267730415616 rfl
  have hInt115 : (-94331864875840203374400729758808546616088915595583263239603102558063387936740178075404373464815429886910039347149761469970442946213995125855796777933542187569057547331076599409 : Int) * 1099511627776 < ((-1941147649435 : Int)+1) * 53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258370918770193586942922413248841077840635143006321823288038875134776663403061921170762258764093347547605593226559485803742234546100063422037878915556180210196206732269584383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) + ((q11EdgeS001G016082E2LogK : Rat) * L2.hi))) = N3.frac (-1941147649435) 1099511627776 := root129_rdn_cert (-1941147649435 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1941147647836 : Int)-1) * 53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 < (-94331864798191718319813756481317026550470976287005464903583782606543964079582337390212025824036903565610798747651361745999643475658197064127274823211506812546725334451170333071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43594461776220219605844282748802828154108101710221399601215407632797670637405612736413183591318437563683041270071518082357308595903287356305172314044954787215695496864705019903 rfl
  have hInt119 : (-94331864798191718319813756481317026550470976287005464903583782606543964079582337390212025824036903565610798747651361745999643475658197064127274823211506812546725334451170333071 : Int) * 1099511627776 ≤ (-1941147647836 : Int) * 53431784197879987971513417510470942461646338303768089524517953464719707873159867664066178362923047388751359375545989188850797407298324054616938806896492544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9837322421659768365669134761668114307538236593546689923302545831922037235754254927652994771604609825068318105474471106493488811395036698311766492851537756784304503135294980096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) + ((q11EdgeS001G016082E2LogUp - q11EdgeS001G016082E2LogDown) / q11EdgeS001G016082E2LogDown)) + ((q11EdgeS001G016082E2LogK : Rat) * L2.lo))) = N3.frac (-1941147647836) 1099511627776 := root129_rup_cert (-1941147647836 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082E2LogPositive.lo = N3.frac (-1941147649435) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G016082E2LogPositive.hi = N3.frac (-485286911959) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1941147649435 : Int) * 1099511627776 = (-1941147649435 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) + ((q11EdgeS001G016082E2LogK : Rat) * L2.hi))) = q11EdgeS001G016082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1941147647836 : Int) * 274877906944 = (-485286911959 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082E2LogY * q11EdgeS001G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E2LogY) * q11EdgeS001G016082E2LogP6) / ((1 : Rat) - (q11EdgeS001G016082E2LogY ^ 2))))) + ((q11EdgeS001G016082E2LogUp - q11EdgeS001G016082E2LogDown) / q11EdgeS001G016082E2LogDown)) + ((q11EdgeS001G016082E2LogK : Rat) * L2.lo))) = q11EdgeS001G016082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082E2LogValue : QI := ⟨((-1941147649435 : Rat) / 1099511627776), ((-485286911959 : Rat) / 274877906944)⟩
theorem q11EdgeS001G016082E2LogValue_exact : logI q11EdgeS001G016082E2LogArgument = q11EdgeS001G016082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082E2LogArgument q11EdgeS001G016082E2LogK q11EdgeS001G016082E2LogPositive q11EdgeS001G016082E2LogValue q11EdgeS001G016082E2LogK_exact q11EdgeS001G016082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E2LogArgument = N3.frac (1048288095505747196764413282280837934561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (1048288095505747196764413282280837934561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048288095505747196764413282280837934560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082E2LogPositive.lo = N3.frac (-1941147649435) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082E2LogPositive.hi = N3.frac (-485286911959) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G016082E2LogValue.lo = N3.frac (-1941147649435) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082E2LogValue.hi = N3.frac (-485286911959) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1941147649435 : Int) * 1099511627776 = (-1941147649435 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082E2LogPositive.lo = q11EdgeS001G016082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-485286911959 : Int) * 274877906944 = (-485286911959 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G016082E2LogPositive.hi = q11EdgeS001G016082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082E2AtanMagnitude : Rat := ((31434143672615444081 : Rat) / 7757751418750000000)
def q11EdgeS001G016082E2AtanReduced : Rat := ((7757751418750000000 : Rat) / 31434143672615444081)
def q11EdgeS001G016082E2AtanRatio : Rat := ((-403137997615444081 : Rat) / 133494326109211776324)
def q11EdgeS001G016082E2AtanDown : Rat := ((-415050333 : Rat) / 137438953472)
def q11EdgeS001G016082E2AtanUp : Rat := ((-3320402663 : Rat) / 1099511627776)
def q11EdgeS001G016082E2AtanIndex : Nat := 1
theorem q11EdgeS001G016082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082E2AtanArgument = q11EdgeS001G016082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082E2AtanArgument = N3.frac (31434143672615444081) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (31434143672615444081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31434143672615444081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082E2AtanMagnitude = N3.frac (31434143672615444081) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31434143672615444081 : Int) * 7757751418750000000 = (31434143672615444081 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082E2AtanArgument = q11EdgeS001G016082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082E2AtanMagnitude = q11EdgeS001G016082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G016082E2AtanMagnitude = N3.frac (31434143672615444081) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (31434143672615444081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23676392253865444080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (31434143672615444081 : Int) = (7757751418750000000 : Int) * 1 * (31434143672615444081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082E2AtanMagnitude) = N3.frac (7757751418750000000) (31434143672615444081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082E2AtanReduced = N3.frac (7757751418750000000) (31434143672615444081) := rfl
  have hInt14 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 31434143672615444081 = (7757751418750000000 : Int) * 31434143672615444081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082E2AtanMagnitude) = q11EdgeS001G016082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082E2AtanIndex_exact : atIdx q11EdgeS001G016082E2AtanReduced = q11EdgeS001G016082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G016082E2AtanReduced = N3.frac (7757751418750000000) (31434143672615444081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (31434143672615444081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31434143672615444080 rfl
  have hInt12 : (1 : Int) * 31434143672615444081 ≤ (7757751418750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30627867677384555919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G016082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (31434143672615444081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31434143672615444080 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7757751418750000000 : Int) * 8 < (3 : Int) * 31434143672615444081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32240419667846332242 rfl
  have hBridge25 : q11EdgeS001G016082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G016082E2AtanIndex]
theorem q11EdgeS001G016082E2AtanRatio_exact : (q11EdgeS001G016082E2AtanReduced - (q11EdgeS001G016082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082E2AtanReduced * ((q11EdgeS001G016082E2AtanIndex : Rat) / 4)) = q11EdgeS001G016082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G016082E2AtanReduced = N3.frac (7757751418750000000) (31434143672615444081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G016082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G016082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G016082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125736574690461776324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 4 - (1 : Int) * 31434143672615444081) * (125736574690461776324 : Int) = (-403137997615444081 : Int) * 31434143672615444081 * 4 := rfl
  have hBridge16 : (q11EdgeS001G016082E2AtanReduced - ((q11EdgeS001G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-403137997615444081) (125736574690461776324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (1 : Int) * (31434143672615444081 : Int) = (1939437854687500000 : Int) * 31434143672615444081 * 4 := rfl
  have hBridge22 : (q11EdgeS001G016082E2AtanReduced * ((q11EdgeS001G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1939437854687500000) (31434143672615444081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 31434143672615444081 + (1939437854687500000 : Int) * 1) * (31434143672615444081 : Int) = (33373581527302944081 : Int) * 1 * 31434143672615444081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082E2AtanReduced * ((q11EdgeS001G016082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33373581527302944081) (31434143672615444081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125736574690461776324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31434143672615444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133494326109211776324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33373581527302944081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-403137997615444081 : Int) * 31434143672615444081 * (133494326109211776324 : Int) = (-403137997615444081 : Int) * 125736574690461776324 * (33373581527302944081 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082E2AtanReduced - ((q11EdgeS001G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082E2AtanReduced * ((q11EdgeS001G016082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-403137997615444081) (133494326109211776324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082E2AtanRatio = N3.frac (-403137997615444081) (133494326109211776324) := rfl
  have hInt35 : (133494326109211776324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (133494326109211776324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-403137997615444081 : Int) * 133494326109211776324 = (-403137997615444081 : Int) * 133494326109211776324 := rfl
  have hBridge38 : ((q11EdgeS001G016082E2AtanReduced - ((q11EdgeS001G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082E2AtanReduced * ((q11EdgeS001G016082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082E2AtanDown_exact : rdn q11EdgeS001G016082E2AtanRatio = q11EdgeS001G016082E2AtanDown := by
  have hBridge1 : q11EdgeS001G016082E2AtanRatio = N3.frac (-403137997615444081) (133494326109211776324) := rfl
  have hInt2 : 0 < (133494326109211776324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-3320402664 : Int) * 133494326109211776324 ≤ (-403137997615444081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65397409068967333280 rfl
  have hInt4 : (-403137997615444081 : Int) * 1099511627776 < ((-3320402664 : Int)+1) * 133494326109211776324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68096917040244443043 rfl
  have hBridge5 : (rdn q11EdgeS001G016082E2AtanRatio) = N3.frac (-3320402664) 1099511627776 := root129_rdn_cert (-3320402664 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-3320402664 : Int) * 137438953472 = (-415050333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082E2AtanRatio) = q11EdgeS001G016082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082E2AtanUp_exact : rup q11EdgeS001G016082E2AtanRatio = q11EdgeS001G016082E2AtanUp := by
  have hBridge1 : q11EdgeS001G016082E2AtanRatio = N3.frac (-403137997615444081) (133494326109211776324) := rfl
  have hInt2 : 0 < (133494326109211776324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-3320402663 : Int)-1) * 133494326109211776324 < (-403137997615444081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65397409068967333279 rfl
  have hInt4 : (-403137997615444081 : Int) * 1099511627776 ≤ (-3320402663 : Int) * 133494326109211776324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68096917040244443044 rfl
  have hBridge5 : (rup q11EdgeS001G016082E2AtanRatio) = N3.frac (-3320402663) 1099511627776 := root129_rup_cert (-3320402663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082E2AtanUp = N3.frac (-3320402663) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-3320402663 : Int) * 1099511627776 = (-3320402663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082E2AtanRatio) = q11EdgeS001G016082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082E2AtanH0 : Rat := ((925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G016082E2AtanH1 : Rat := ((49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G016082E2AtanH2 : Rat := ((518975592690391394155606627856974110105364621725002699728339393373333 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G016082E2AtanH3 : Rat := ((3924903315136479113885152573489541020469233335 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G016082E2AtanH4 : Rat := ((207782574845254078704623 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G016082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082E2AtanP1 : Rat := ((172266778923410889 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G016082E2AtanP2 : Rat := ((29675843120647322088978953923770321 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G016082E2AtanP3 : Rat := ((5112161906230376128458111647911763755734528346425369 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G016082E2AtanP4 : Rat := ((880655664921270991921719261133913046557022984829165803459431960443041 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G016082E2AtanP5 : Rat := ((151707714736642007891055566996426428394632137238382257004271105236619467619619323673449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G016082E2AtanP6 : Rat := ((26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G016082E2AtanH6_exact : hsum (-q11EdgeS001G016082E2AtanDown ^ 2) 6 0 = q11EdgeS001G016082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge8 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (-172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082E2AtanH5_exact : hsum (-q11EdgeS001G016082E2AtanDown ^ 2) 5 1 = q11EdgeS001G016082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge8 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (-172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-172266778923410889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH6)) = q11EdgeS001G016082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E2AtanDown ^ 2) 5 0 q11EdgeS001G016082E2AtanH6 q11EdgeS001G016082E2AtanH5 q11EdgeS001G016082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a6e46a859c202f5 : q11EdgeS001G016082E2AtanH4 = N3.frac (207782574845254078704623) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanH4_exact : hsum (-q11EdgeS001G016082E2AtanDown ^ 2) 4 2 = q11EdgeS001G016082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge8 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (-172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E2AtanH4 = N3.frac (207782574845254078704623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5a6e46a859c202f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-172266778923410889 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-172266778923410889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH5) = N3.frac (-172266778923410889) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-172266778923410889 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207782574845254078704623 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH5)) = N3.frac (207782574845254078704623) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207782574845254078704623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207782574845254078704623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH5)) = q11EdgeS001G016082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E2AtanDown ^ 2) 4 1 q11EdgeS001G016082E2AtanH5 q11EdgeS001G016082E2AtanH4 q11EdgeS001G016082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a7874a3d56a71ca : q11EdgeS001G016082E2AtanH3 = N3.frac (3924903315136479113885152573489541020469233335) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanH3_exact : hsum (-q11EdgeS001G016082E2AtanDown ^ 2) 3 3 = q11EdgeS001G016082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge8 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (-172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E2AtanH3 = N3.frac (3924903315136479113885152573489541020469233335) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8a7874a3d56a71ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E2AtanH4 = N3.frac (207782574845254078704623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5a6e46a859c202f5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-172266778923410889 : Int) * (207782574845254078704623 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-3977114987222717876263213795800654759983 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH4) = N3.frac (-3977114987222717876263213795800654759983) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-3977114987222717876263213795800654759983 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924903315136479113885152573489541020469233335 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH4)) = N3.frac (3924903315136479113885152573489541020469233335) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924903315136479113885152573489541020469233335 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924903315136479113885152573489541020469233335 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH4)) = q11EdgeS001G016082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E2AtanDown ^ 2) 3 2 q11EdgeS001G016082E2AtanH4 q11EdgeS001G016082E2AtanH3 q11EdgeS001G016082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a3eba245ef099d1a : q11EdgeS001G016082E2AtanH2 = N3.frac (518975592690391394155606627856974110105364621725002699728339393373333) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanH2_exact : hsum (-q11EdgeS001G016082E2AtanDown ^ 2) 2 4 = q11EdgeS001G016082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge8 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (-172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E2AtanH2 = N3.frac (518975592690391394155606627856974110105364621725002699728339393373333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a3eba245ef099d1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E2AtanH3 = N3.frac (3924903315136479113885152573489541020469233335) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8a7874a3d56a71ca
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-172266778923410889 : Int) * (3924903315136479113885152573489541020469233335 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-676130451684378346682513630756072430081681780664106581020784815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH3) = N3.frac (-676130451684378346682513630756072430081681780664106581020784815) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-676130451684378346682513630756072430081681780664106581020784815 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518975592690391394155606627856974110105364621725002699728339393373333 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH3)) = N3.frac (518975592690391394155606627856974110105364621725002699728339393373333) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518975592690391394155606627856974110105364621725002699728339393373333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518975592690391394155606627856974110105364621725002699728339393373333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH3)) = q11EdgeS001G016082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E2AtanDown ^ 2) 2 3 q11EdgeS001G016082E2AtanH3 q11EdgeS001G016082E2AtanH2 q11EdgeS001G016082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5b7b9455386f131c : q11EdgeS001G016082E2AtanH1 = N3.frac (49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanH1_exact : hsum (-q11EdgeS001G016082E2AtanDown ^ 2) 1 5 = q11EdgeS001G016082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge8 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (-172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E2AtanH1 = N3.frac (49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5b7b9455386f131c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E2AtanH2 = N3.frac (518975592690391394155606627856974110105364621725002699728339393373333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a3eba245ef099d1a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-172266778923410889 : Int) * (518975592690391394155606627856974110105364621725002699728339393373333 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-89402253692641790445650603451544095340969031762133646139735959070444564759664134423037 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH2) = N3.frac (-89402253692641790445650603451544095340969031762133646139735959070444564759664134423037) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-89402253692641790445650603451544095340969031762133646139735959070444564759664134423037 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH2)) = N3.frac (49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH2)) = q11EdgeS001G016082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E2AtanDown ^ 2) 1 4 q11EdgeS001G016082E2AtanH2 q11EdgeS001G016082E2AtanH1 q11EdgeS001G016082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_37aa2d9eee6517c8 : q11EdgeS001G016082E2AtanH0 = N3.frac (925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanH0_exact : hsum (-q11EdgeS001G016082E2AtanDown ^ 2) 0 6 = q11EdgeS001G016082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge8 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (-172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E2AtanH0 = N3.frac (925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_37aa2d9eee6517c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E2AtanH1 = N3.frac (49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5b7b9455386f131c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-172266778923410889 : Int) * (49015909973787493525463137425540307368014935315491304629993710354712588691861010500134730249 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2814604309061420323455490578499567842088313231570007373526939907741294304346595988708367105420704533668093787 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH1) = N3.frac (-2814604309061420323455490578499567842088313231570007373526939907741294304346595988708367105420704533668093787) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2814604309061420323455490578499567842088313231570007373526939907741294304346595988708367105420704533668093787 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH1)) = N3.frac (925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082E2AtanDown ^ 2)) * q11EdgeS001G016082E2AtanH1)) = q11EdgeS001G016082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E2AtanDown ^ 2) 0 5 q11EdgeS001G016082E2AtanH1 q11EdgeS001G016082E2AtanH0 q11EdgeS001G016082E2AtanH1_exact hBridge33
theorem q11EdgeS001G016082E2AtanP0_exact : (q11EdgeS001G016082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4140ebdc72bed07b : q11EdgeS001G016082E2AtanP1 = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanP1_exact : (q11EdgeS001G016082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G016082E2AtanP1 = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4140ebdc72bed07b
  have hBridge2 : q11EdgeS001G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge10 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (172266778923410889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E2AtanP0 * (q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172266778923410889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (172266778923410889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E2AtanP0 * (q11EdgeS001G016082E2AtanDown ^ 2)) = q11EdgeS001G016082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2AtanDown ^ 2) 0 q11EdgeS001G016082E2AtanP0 q11EdgeS001G016082E2AtanP1 q11EdgeS001G016082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69de31e8ee4e3635 : q11EdgeS001G016082E2AtanP2 = N3.frac (29675843120647322088978953923770321) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanP2_exact : (q11EdgeS001G016082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G016082E2AtanP2 = N3.frac (29675843120647322088978953923770321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_69de31e8ee4e3635
  have hBridge2 : q11EdgeS001G016082E2AtanP1 = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4140ebdc72bed07b
  have hBridge3 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge10 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172266778923410889 : Int) * (172266778923410889 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (29675843120647322088978953923770321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E2AtanP1 * (q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (29675843120647322088978953923770321) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29675843120647322088978953923770321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (29675843120647322088978953923770321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E2AtanP1 * (q11EdgeS001G016082E2AtanDown ^ 2)) = q11EdgeS001G016082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2AtanDown ^ 2) 1 q11EdgeS001G016082E2AtanP1 q11EdgeS001G016082E2AtanP2 q11EdgeS001G016082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6fa41ae6abad468d : q11EdgeS001G016082E2AtanP3 = N3.frac (5112161906230376128458111647911763755734528346425369) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanP3_exact : (q11EdgeS001G016082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G016082E2AtanP3 = N3.frac (5112161906230376128458111647911763755734528346425369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6fa41ae6abad468d
  have hBridge2 : q11EdgeS001G016082E2AtanP2 = N3.frac (29675843120647322088978953923770321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_69de31e8ee4e3635
  have hBridge3 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge10 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29675843120647322088978953923770321 : Int) * (172266778923410889 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5112161906230376128458111647911763755734528346425369 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E2AtanP2 * (q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (5112161906230376128458111647911763755734528346425369) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5112161906230376128458111647911763755734528346425369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5112161906230376128458111647911763755734528346425369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E2AtanP2 * (q11EdgeS001G016082E2AtanDown ^ 2)) = q11EdgeS001G016082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2AtanDown ^ 2) 2 q11EdgeS001G016082E2AtanP2 q11EdgeS001G016082E2AtanP3 q11EdgeS001G016082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_48aa20716329a44e : q11EdgeS001G016082E2AtanP4 = N3.frac (880655664921270991921719261133913046557022984829165803459431960443041) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanP4_exact : (q11EdgeS001G016082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G016082E2AtanP4 = N3.frac (880655664921270991921719261133913046557022984829165803459431960443041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_48aa20716329a44e
  have hBridge2 : q11EdgeS001G016082E2AtanP3 = N3.frac (5112161906230376128458111647911763755734528346425369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6fa41ae6abad468d
  have hBridge3 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge10 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5112161906230376128458111647911763755734528346425369 : Int) * (172266778923410889 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (880655664921270991921719261133913046557022984829165803459431960443041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E2AtanP3 * (q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (880655664921270991921719261133913046557022984829165803459431960443041) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (880655664921270991921719261133913046557022984829165803459431960443041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (880655664921270991921719261133913046557022984829165803459431960443041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E2AtanP3 * (q11EdgeS001G016082E2AtanDown ^ 2)) = q11EdgeS001G016082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2AtanDown ^ 2) 3 q11EdgeS001G016082E2AtanP3 q11EdgeS001G016082E2AtanP4 q11EdgeS001G016082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17b9df45262c2e9a : q11EdgeS001G016082E2AtanP5 = N3.frac (151707714736642007891055566996426428394632137238382257004271105236619467619619323673449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanP5_exact : (q11EdgeS001G016082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G016082E2AtanP5 = N3.frac (151707714736642007891055566996426428394632137238382257004271105236619467619619323673449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_17b9df45262c2e9a
  have hBridge2 : q11EdgeS001G016082E2AtanP4 = N3.frac (880655664921270991921719261133913046557022984829165803459431960443041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_48aa20716329a44e
  have hBridge3 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge10 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (880655664921270991921719261133913046557022984829165803459431960443041 : Int) * (172266778923410889 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (151707714736642007891055566996426428394632137238382257004271105236619467619619323673449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E2AtanP4 * (q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (151707714736642007891055566996426428394632137238382257004271105236619467619619323673449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151707714736642007891055566996426428394632137238382257004271105236619467619619323673449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (151707714736642007891055566996426428394632137238382257004271105236619467619619323673449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E2AtanP4 * (q11EdgeS001G016082E2AtanDown ^ 2)) = q11EdgeS001G016082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2AtanDown ^ 2) 4 q11EdgeS001G016082E2AtanP4 q11EdgeS001G016082E2AtanP5 q11EdgeS001G016082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3993d6a5f976cb4a : q11EdgeS001G016082E2AtanP6 = N3.frac (26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanP6_exact : (q11EdgeS001G016082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G016082E2AtanP6 = N3.frac (26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3993d6a5f976cb4a
  have hBridge2 : q11EdgeS001G016082E2AtanP5 = N3.frac (151707714736642007891055566996426428394632137238382257004271105236619467619619323673449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_17b9df45262c2e9a
  have hBridge3 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-415050333 : Int) * (-415050333 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (172266778923410889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E2AtanDown ^ 2) = (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanDown) := pow_two q11EdgeS001G016082E2AtanDown
  have hBridge10 : (q11EdgeS001G016082E2AtanDown ^ 2) = N3.frac (172266778923410889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151707714736642007891055566996426428394632137238382257004271105236619467619619323673449 : Int) * (172266778923410889 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E2AtanP5 * (q11EdgeS001G016082E2AtanDown ^ 2)) = N3.frac (26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E2AtanP5 * (q11EdgeS001G016082E2AtanDown ^ 2)) = q11EdgeS001G016082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E2AtanDown ^ 2) 5 q11EdgeS001G016082E2AtanP5 q11EdgeS001G016082E2AtanP6 q11EdgeS001G016082E2AtanP5_exact hBridge19
def q11EdgeS001G016082E2AtanSeries : QI := ⟨((-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013 : Rat) / (5005 * 2 ^ 481)), ((-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G016082E2AtanShifted : QI := ⟨((721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747 : Rat) / (477313995361328125 * 2 ^ 481)), ((721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS001G016082E2AtanPositive : QI := ⟨((3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531 : Rat) / (477313995361328125 * 2 ^ 481)), ((3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS001G016082E2AtanValue : QI := ⟨((1461072330083 : Rat) / 1099511627776), ((1461072330085 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e35b02e1432956d8 : q11EdgeS001G016082E2AtanSeries.lo = N3.frac (-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4400c386a5b4cba9 : q11EdgeS001G016082E2AtanSeries.hi = N3.frac (-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanSeries_exact : atser q11EdgeS001G016082E2AtanRatio = q11EdgeS001G016082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082E2AtanRatio q11EdgeS001G016082E2AtanDown q11EdgeS001G016082E2AtanUp q11EdgeS001G016082E2AtanH0 q11EdgeS001G016082E2AtanP6 q11EdgeS001G016082E2AtanSeries
    q11EdgeS001G016082E2AtanDown_exact q11EdgeS001G016082E2AtanUp_exact q11EdgeS001G016082E2AtanH0_exact q11EdgeS001G016082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E2AtanDown = N3.frac (-415050333) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G016082E2AtanUp = N3.frac (-3320402663) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082E2AtanH0 = N3.frac (925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_37aa2d9eee6517c8
  have hBridge7 : q11EdgeS001G016082E2AtanP6 = N3.frac (26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3993d6a5f976cb4a
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-415050333 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415050332 rfl
  have hBridge11 : q11EdgeS001G016082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-415050333 : Int) * (925886613228446950342825374987649730104746999768384455820268865676950344766878886155139984756105792778776376844453 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-384289547140709111812624136049473891367335367134618891260226380848750511019957889069359940334636633076060130541823706852849 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanH0) = N3.frac (-384289547140709111812624136049473891367335367134618891260226380848750511019957889069359940334636633076060130541823706852849) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G016082E2AtanDown) = N3.frac (415050333) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-415050333) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (415050333 : Int) * (26134199355512992971963714926862154602160178844292034021758280399751821382466488425103576892200286786161 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (10847008145194053118840199544311207912724064748662963869978103525424366582149236382179885148598834133291622841613 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G016082E2AtanDown) * q11EdgeS001G016082E2AtanP6) = N3.frac (10847008145194053118840199544311207912724064748662963869978103525424366582149236382179885148598834133291622841613) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10847008145194053118840199544311207912724064748662963869978103525424366582149236382179885148598834133291622841613 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (10847008145194053118840199544311207912724064748662963869978103525424366582149236382179885148598834133291622841613 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G016082E2AtanDown) * q11EdgeS001G016082E2AtanP6) / (13 : Rat)) = N3.frac (10847008145194053118840199544311207912724064748662963869978103525424366582149236382179885148598834133291622841613) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-384289547140709111812624136049473891367335367134618891260226380848750511019957889069359940334636633076060130541823706852849 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (10847008145194053118840199544311207912724064748662963869978103525424366582149236382179885148598834133291622841613 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanH0) - (((-q11EdgeS001G016082E2AtanDown) * q11EdgeS001G016082E2AtanP6) / (13 : Rat))) = N3.frac (-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-384289547140709111812624136049473891367335367134618891260226380848750511019957889069359940334636633076060130541823706852849 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (10847008145194053118840199544311207912724064748662963869978103525424366582149236382179885148598834133291622841613 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-94367316010990839059372871345106202099553361208152046346868803385128463927129357355874380343246240972296614227670898119185032845037464593239814003 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanH0) + (((-q11EdgeS001G016082E2AtanDown) * q11EdgeS001G016082E2AtanP6) / (13 : Rat))) = N3.frac (-94367316010990839059372871345106202099553361208152046346868803385128463927129357355874380343246240972296614227670898119185032845037464593239814003) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-3320402663 : Int) * 137438953472 - (-415050333 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS001G016082E2AtanUp - q11EdgeS001G016082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-94367316010990839059372871345106202099553361208152046346868803385128463927129357355874380343246240972296614227670898119185032845037464593239814003 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanH0) + (((-q11EdgeS001G016082E2AtanDown) * q11EdgeS001G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G016082E2AtanUp - q11EdgeS001G016082E2AtanDown)) = N3.frac (-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G016082E2AtanSeries.lo = N3.frac (-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e35b02e1432956d8
  have hBridge53 : q11EdgeS001G016082E2AtanSeries.hi = N3.frac (-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4400c386a5b4cba9
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanH0) - (((-q11EdgeS001G016082E2AtanDown) * q11EdgeS001G016082E2AtanP6) / (13 : Rat))) = q11EdgeS001G016082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G016082E2AtanDown * q11EdgeS001G016082E2AtanH0) + (((-q11EdgeS001G016082E2AtanDown) * q11EdgeS001G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G016082E2AtanUp - q11EdgeS001G016082E2AtanDown)) = q11EdgeS001G016082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9ed2633fc92eac5d : q11EdgeS001G016082E2AtanShifted.lo = N3.frac (721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8eb2911fbb6419a0 : q11EdgeS001G016082E2AtanShifted.hi = N3.frac (721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanShifted_exact : atanS q11EdgeS001G016082E2AtanReduced = q11EdgeS001G016082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082E2AtanReduced q11EdgeS001G016082E2AtanRatio q11EdgeS001G016082E2AtanIndex q11EdgeS001G016082E2AtanSeries q11EdgeS001G016082E2AtanShifted
    q11EdgeS001G016082E2AtanIndex_exact q11EdgeS001G016082E2AtanRatio_exact q11EdgeS001G016082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G016082E2AtanSeries.lo = N3.frac (-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e35b02e1432956d8
  have hBridge9 : q11EdgeS001G016082E2AtanSeries.hi = N3.frac (-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4400c386a5b4cba9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-94367316010990839059372871345114554295825160629053553300517923015221261456985827838054263482960817734564869139685176630749453947320099142827856013 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G016082E2AtanSeries.lo) = N3.frac (721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-94367315982570309253907930038861157892682558907839741579368593293653007310730141441752844356936973715871718558673894832940015496933240521745936243 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G016082E2AtanSeries.hi) = N3.frac (721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G016082E2AtanShifted.lo = N3.frac (721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9ed2633fc92eac5d
  have hBridge21 : q11EdgeS001G016082E2AtanShifted.hi = N3.frac (721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8eb2911fbb6419a0
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G016082E2AtanSeries.lo) = q11EdgeS001G016082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G016082E2AtanSeries.hi) = q11EdgeS001G016082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G016082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8484c64336a12402 : q11EdgeS001G016082E2AtanPositive.lo = N3.frac (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2ad8a18e443cda0 : q11EdgeS001G016082E2AtanPositive.hi = N3.frac (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E2AtanPositive_exact : atanP q11EdgeS001G016082E2AtanMagnitude = q11EdgeS001G016082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082E2AtanMagnitude q11EdgeS001G016082E2AtanReduced q11EdgeS001G016082E2AtanShifted q11EdgeS001G016082E2AtanPositive
    q11EdgeS001G016082E2AtanReduced_exact q11EdgeS001G016082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E2AtanMagnitude = N3.frac (31434143672615444081) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (31434143672615444081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23676392253865444080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082E2AtanShifted.lo = N3.frac (721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9ed2633fc92eac5d
  have hBridge24 : q11EdgeS001G016082E2AtanShifted.hi = N3.frac (721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8eb2911fbb6419a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (721063439047675705728865216619632510372762565528044273982292297152757240923973320613005201308953019541354043122975242413008362082876919264117833644977748569245949 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082E2AtanShifted.hi) = N3.frac (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (721063439044965312789491976407804320439424192509619953650505544019200781822634361040403753122346082921261491055758141214771021765013701031824820239835979973375747 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082E2AtanShifted.lo) = N3.frac (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082E2AtanPositive.lo = N3.frac (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8484c64336a12402
  have hBridge46 : q11EdgeS001G016082E2AtanPositive.hi = N3.frac (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e2ad8a18e443cda0
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082E2AtanShifted.hi) = q11EdgeS001G016082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082E2AtanShifted.lo) = q11EdgeS001G016082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082E2AtanValue_exact : atanI q11EdgeS001G016082E2AtanArgument = q11EdgeS001G016082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082E2AtanArgument q11EdgeS001G016082E2AtanMagnitude q11EdgeS001G016082E2AtanPositive q11EdgeS001G016082E2AtanValue
    q11EdgeS001G016082E2AtanMagnitude_exact q11EdgeS001G016082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E2AtanArgument = N3.frac (31434143672615444081) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (31434143672615444081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31434143672615444081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082E2AtanPositive.lo = N3.frac (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8484c64336a12402
  have hBridge10 : q11EdgeS001G016082E2AtanPositive.hi = N3.frac (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e2ad8a18e443cda0
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1461072330083 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 430868243250498347470760913315360439139591470675508974492586187367622543994720271153840404539427322448333846854902937849613242830999620906271526325380391481901056 rfl
  have hInt13 : (3960080118662655027509280321810159876540526488118057658822177845484772829626248568692770110321819043281451433953240719433615925429358139501533571486438886064502531 : Int) * 1099511627776 < ((1461072330083 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2549240302879022282042959434111015400145636057713121055195310652332119878641870100684182217727871817653086324932862593230960243168076815700704473674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS001G016082E2AtanPositive.lo) = N3.frac (1461072330083) 1099511627776 := root129_rdn_cert (1461072330083 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1461072330085 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 430868266187146336999902787753570479767700585800477717640759693543722999476555096872330214913720625637972686465383375706138240939468011391066475450053384300658687 rfl
  have hInt17 : (3960080118665365420463554104752635669621433462873613858350390736260272438876027012463870270621608931760734099131794316332360366606160185389229452321576036843407613 : Int) * 1099511627776 ≤ (1461072330085 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2549240279942374292513817559672805359517526942588152312047137146156019423160035274965692407353578514463447485322382155374435245059608425215909524549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS001G016082E2AtanPositive.hi) = N3.frac (1461072330085) 1099511627776 := root129_rup_cert (1461072330085 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082E2AtanValue.lo = N3.frac (1461072330083) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082E2AtanValue.hi = N3.frac (1461072330085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461072330083 : Int) * 1099511627776 = (1461072330083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082E2AtanPositive.lo) = q11EdgeS001G016082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1461072330085 : Int) * 1099511627776 = (1461072330085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082E2AtanPositive.hi) = q11EdgeS001G016082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082E2 : EV := ⟨⟨((-686539232571 : Rat) / 1099511627776), ((-85817404031 : Rat) / 137438953472)⟩, ⟨((-1941147649435 : Rat) / 2199023255552), ((-485286911959 : Rat) / 549755813888)⟩, ⟨((1461072330083 : Rat) / 1099511627776), ((1461072330085 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082E2AtU_exact : edge q11EdgeS001G016082E2U q11EdgeS001G016082Y = q11EdgeS001G016082E2 := by
  refine q11Edge082_exact q11EdgeS001G016082E2U q11EdgeS001G016082Y q11EdgeS001G016082E2LogArgument q11EdgeS001G016082E2AtanArgument q11EdgeS001G016082E2LogValue q11EdgeS001G016082E2AtanValue q11EdgeS001G016082E2
    q11EdgeS001G016082E2LogArgument_exact q11EdgeS001G016082E2AtanArgument_exact q11EdgeS001G016082E2LogValue_exact q11EdgeS001G016082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E2U = N3.frac (31434143672615444081) (78271896254945845000) := rfl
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
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (31434143672615444081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31434143672615444081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082E2LogValue.lo = N3.frac (-1941147649435) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082E2LogValue.hi = N3.frac (-485286911959) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1941147649435 : Int) * (2199023255552 : Int) = (-1941147649435 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.lo) = N3.frac (-1941147649435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-485286911959 : Int) * (549755813888 : Int) = (-485286911959 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.hi) = N3.frac (-485286911959) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082E2AtanValue.lo = N3.frac (1461072330083) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082E2AtanValue.hi = N3.frac (1461072330085) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1941147649435 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4140170904987 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4140170904987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31434143672615444081 : Int) * (-4140170904987 : Int) * (172121720120779408653355581440000 : Int) = (-130142727056543662970066662531947 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.lo) - (1 : Rat))) = N3.frac (-130142727056543662970066662531947) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1461072330083 : Int) * (1075760750754871304083472384 : Int) = (141682949269972019440703125 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082E2AtanValue.lo) = N3.frac (141682949269972019440703125) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130142727056543662970066662531947 : Int) * 1075760750754871304083472384 + (141682949269972019440703125 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (-107473455173348139859554162531947 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E2AtanValue.lo)) = N3.frac (-107473455173348139859554162531947) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-485286911959 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1035042725847 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1035042725847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43030430030194852163338895360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31434143672615444081 : Int) * (-1035042725847 : Int) * (43030430030194852163338895360000 : Int) = (-32535681751570116809388641861607 : Int) * 78271896254945845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.hi) - (1 : Rat))) = N3.frac (-32535681751570116809388641861607) (43030430030194852163338895360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1461072330085 : Int) * (1075760750754871304083472384 : Int) = (141682949270165963226171875 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082E2AtanValue.hi) = N3.frac (141682949270165963226171875) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43030430030194852163338895360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43030430030194852163338895360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32535681751570116809388641861607 : Int) * 1075760750754871304083472384 + (141682949270165963226171875 : Int) * 43030430030194852163338895360000) * (43030430030194852163338895360000 : Int) = (-26868363780763478280341766861607 : Int) * 43030430030194852163338895360000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E2AtanValue.hi)) = N3.frac (-26868363780763478280341766861607) (43030430030194852163338895360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-686539232571 : Int) * 172121720120779408653355581440000 ≤ (-107473455173348139859554162531947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161363138333832174659575509680128 rfl
  have hInt80 : (-107473455173348139859554162531947 : Int) * 1099511627776 < ((-686539232571 : Int)+1) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10758581786947233993780071759871 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E2AtanValue.lo))) = N3.frac (-686539232571) 1099511627776 := root129_rdn_cert (-686539232571 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43030430030194852163338895360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-686539232248 : Int)-1) * 43030430030194852163338895360000 < (-26868363780763478280341766861607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9314092020544621248740975443967 rfl
  have hInt84 : (-26868363780763478280341766861607 : Int) * 1099511627776 ≤ (-686539232248 : Int) * 43030430030194852163338895360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33716338009650230914597919916032 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E2AtanValue.hi))) = N3.frac (-686539232248) 1099511627776 := root129_rup_cert (-686539232248 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082E2.g.lo = N3.frac (-686539232571) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-686539232571 : Int) * 1099511627776 = (-686539232571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E2AtanValue.lo))) = q11EdgeS001G016082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082E2.g.hi = N3.frac (-85817404031) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-686539232248 : Int) * 137438953472 = (-85817404031 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E2AtanValue.hi))) = q11EdgeS001G016082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082E2.l.lo = N3.frac (-1941147649435) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1941147649435 : Int) * 2199023255552 = (-1941147649435 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.lo) = q11EdgeS001G016082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082E2.l.hi = N3.frac (-485286911959) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-485286911959 : Int) * 549755813888 = (-485286911959 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E2LogValue.hi) = q11EdgeS001G016082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082E2.a.lo = N3.frac (1461072330083) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1461072330083 : Int) * 1099511627776 = (1461072330083 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082E2AtanValue.lo = q11EdgeS001G016082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082E2.a.hi = N3.frac (1461072330085) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1461072330085 : Int) * 1099511627776 = (1461072330085 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082E2AtanValue.hi = q11EdgeS001G016082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082E2_exact : edge (q11EdgeS001G016082X - 2) q11EdgeS001G016082Y = q11EdgeS001G016082E2 := by
  rw [q11EdgeS001G016082E2U_exact]
  exact q11EdgeS001G016082E2AtU_exact

end Li2Lean.P0.Q11Data
end
