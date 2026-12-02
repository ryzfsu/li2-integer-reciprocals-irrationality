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
def q11EdgeS001G016082E0U : Rat := ((187977936182507134081 : Rat) / 78271896254945845000)
def q11EdgeS001G016082E0LogArgument : Rat := ((35395887198509842410803690122460111714561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082E0AtanArgument : Rat := ((187977936182507134081 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082E0U_exact : q11EdgeS001G016082X = q11EdgeS001G016082E0U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082E0U = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187977936182507134081 : Int) * 78271896254945845000 = (187977936182507134081 : Int) * 78271896254945845000 := rfl
  have hBridge6 : q11EdgeS001G016082X = q11EdgeS001G016082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G016082E0LogArgument_exact : q11EdgeS001G016082E0U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082E0LogArgument := by
  have hBridge1 : q11EdgeS001G016082E0U = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187977936182507134081 : Int) * (187977936182507134081 : Int) * (6126489743345005395941623882764025000000 : Int) = (35335704491434724772952127622460111714561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082E0U * q11EdgeS001G016082E0U) = N3.frac (35335704491434724772952127622460111714561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0U ^ 2) = (q11EdgeS001G016082E0U * q11EdgeS001G016082E0U) := pow_two q11EdgeS001G016082E0U
  have hBridge8 : (q11EdgeS001G016082E0U ^ 2) = N3.frac (35335704491434724772952127622460111714561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35335704491434724772952127622460111714561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (35395887198509842410803690122460111714561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082E0U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (35395887198509842410803690122460111714561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082E0LogArgument = N3.frac (35395887198509842410803690122460111714561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35395887198509842410803690122460111714561 : Int) * 6126489743345005395941623882764025000000 = (35395887198509842410803690122460111714561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082E0U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082E0AtanArgument_exact : q11EdgeS001G016082E0U / q11EdgeS001G016082Y = q11EdgeS001G016082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G016082E0U = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187977936182507134081 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (187977936182507134081 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082E0U / q11EdgeS001G016082Y) = N3.frac (187977936182507134081) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082E0AtanArgument = N3.frac (187977936182507134081) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187977936182507134081 : Int) * 7757751418750000000 = (187977936182507134081 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082E0U / q11EdgeS001G016082Y) = q11EdgeS001G016082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082E0LogK : Int := 3
def q11EdgeS001G016082E0LogDown : Rat := ((794055633417 : Rat) / 1099511627776)
def q11EdgeS001G016082E0LogUp : Rat := ((397027816709 : Rat) / 549755813888)
def q11EdgeS001G016082E0LogY : Rat := ((-305455994359 : Rat) / 1893567261193)
theorem q11EdgeS001G016082E0LogK_exact : logRed q11EdgeS001G016082E0LogArgument = q11EdgeS001G016082E0LogK := by
  have hBridge1 : q11EdgeS001G016082E0LogArgument = N3.frac (35395887198509842410803690122460111714561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2924447233705570803788526663085223176959 : Int) * 35395887198509842410803690122460111714561 + (16896038145608515485068864037647224663240 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082E0LogArgument.num = (35395887198509842410803690122460111714561 : Int) ∧ q11EdgeS001G016082E0LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (-2924447233705570803788526663085223176959) (16896038145608515485068864037647224663240) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35395887198509842410803690122460111714561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35395887198509842410803690122460111714561 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35395887198509842410803690122460111714561 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (35395887198509842410803690122460111714561 : Int) * 1 * (24505958973380021583766495531056100000000 : Int) = (35395887198509842410803690122460111714561 : Int) * 6126489743345005395941623882764025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082E0LogArgument / pow2z (2 : Int)) = N3.frac (35395887198509842410803690122460111714561) (24505958973380021583766495531056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24505958973380021583766495531056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24505958973380021583766495531056099999999 rfl
  have hInt41 : (4 : Int) * 24505958973380021583766495531056100000000 < (35395887198509842410803690122460111714561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8163825702009440897345088243155935143682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G016082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G016082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35395887198509842410803690122460111714561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G016082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G016082E0LogDown_exact : rdn (q11EdgeS001G016082E0LogArgument / pow2z q11EdgeS001G016082E0LogK) = q11EdgeS001G016082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G016082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogArgument = N3.frac (35395887198509842410803690122460111714561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49011917946760043167532991062112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35395887198509842410803690122460111714561 : Int) * 1 * (49011917946760043167532991062112200000000 : Int) = (35395887198509842410803690122460111714561 : Int) * 6126489743345005395941623882764025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E0LogArgument / pow2z q11EdgeS001G016082E0LogK) = N3.frac (35395887198509842410803690122460111714561) (49011917946760043167532991062112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49011917946760043167532991062112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794055633417 : Int) * 49011917946760043167532991062112200000000 ≤ (35395887198509842410803690122460111714561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12661110358333147863507647984383991246336 rfl
  have hInt18 : (35395887198509842410803690122460111714561 : Int) * 1099511627776 < ((794055633417 : Int)+1) * 49011917946760043167532991062112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36350807588426895304025343077728208753663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082E0LogArgument / pow2z q11EdgeS001G016082E0LogK)) = N3.frac (794055633417) 1099511627776 := root129_rdn_cert (794055633417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082E0LogDown = N3.frac (794055633417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794055633417 : Int) * 1099511627776 = (794055633417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082E0LogArgument / pow2z q11EdgeS001G016082E0LogK)) = q11EdgeS001G016082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082E0LogUp_exact : rup (q11EdgeS001G016082E0LogArgument / pow2z q11EdgeS001G016082E0LogK) = q11EdgeS001G016082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G016082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogArgument = N3.frac (35395887198509842410803690122460111714561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49011917946760043167532991062112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35395887198509842410803690122460111714561 : Int) * 1 * (49011917946760043167532991062112200000000 : Int) = (35395887198509842410803690122460111714561 : Int) * 6126489743345005395941623882764025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E0LogArgument / pow2z q11EdgeS001G016082E0LogK) = N3.frac (35395887198509842410803690122460111714561) (49011917946760043167532991062112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49011917946760043167532991062112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794055633418 : Int)-1) * 49011917946760043167532991062112200000000 < (35395887198509842410803690122460111714561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12661110358333147863507647984383991246335 rfl
  have hInt18 : (35395887198509842410803690122460111714561 : Int) * 1099511627776 ≤ (794055633418 : Int) * 49011917946760043167532991062112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36350807588426895304025343077728208753664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082E0LogArgument / pow2z q11EdgeS001G016082E0LogK)) = N3.frac (794055633418) 1099511627776 := root129_rup_cert (794055633418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082E0LogUp = N3.frac (397027816709) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794055633418 : Int) * 549755813888 = (397027816709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082E0LogArgument / pow2z q11EdgeS001G016082E0LogK)) = q11EdgeS001G016082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082E0LogY_exact : logCoordinate q11EdgeS001G016082E0LogDown = q11EdgeS001G016082E0LogY := by
  have hBridge1 : q11EdgeS001G016082E0LogDown = N3.frac (794055633417) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794055633417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305455994359 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082E0LogDown - (1 : Rat)) = N3.frac (-305455994359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794055633417 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893567261193 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082E0LogDown + (1 : Rat)) = N3.frac (1893567261193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305455994359 : Int) * 1099511627776 * (1893567261193 : Int) = (-305455994359 : Int) * 1099511627776 * (1893567261193 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082E0LogDown - (1 : Rat)) / (q11EdgeS001G016082E0LogDown + (1 : Rat))) = N3.frac (-305455994359) (1893567261193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082E0LogDown = ((q11EdgeS001G016082E0LogDown - (1 : Rat)) / (q11EdgeS001G016082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082E0LogDown = N3.frac (-305455994359) (1893567261193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt23 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305455994359 : Int) * 1893567261193 = (-305455994359 : Int) * 1893567261193 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082E0LogDown = q11EdgeS001G016082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082E0LogH0 : Rat := ((2071671051049481021096531522959519208635160996059606362094356020296125877457257516095967414647710029241565799197531964780149292 : Rat) / 2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785)
def q11EdgeS001G016082E0LogH1 : Rat := ((193946870942243159519944689027505172535745139265398169129056841049101465636710527469651383877888842147 : Rat) / 572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465)
def q11EdgeS001G016082E0LogH2 : Rat := ((32552138957521027371485548609967053702242114128012410620825281011984181268832 : Rat) / 159730428415467053550341588622702429476661303752499076453921005100658682817785)
def q11EdgeS001G016082E0LogH3 : Rat := ((1299102723125436157924195613981629573144792287544655 : Rat) / 8909558415701285789767606670570719627165865406228693)
def q11EdgeS001G016082E0LogH4 : Rat := ((40281296979690158880003668 : Rat) / 354974100293533949294541651)
def q11EdgeS001G016082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082E0LogP1 : Rat := ((93303364489845439820881 : Rat) / 3585596972661959083783249)
def q11EdgeS001G016082E0LogP2 : Rat := ((8705517825124950990644064400680349297363616161 : Rat) / 12856505650362605757240413666047214469214812996001)
def q11EdgeS001G016082E0LogP3 : Rat := ((812254102710479855679074760888041991385489548561373516581682276857841 : Rat) / 46098247738951530606159188635700556847521299784271017735619337691387787249)
def q11EdgeS001G016082E0LogP4 : Rat := ((75786040603568256777622234491204378940242723580813653633050611995552703008160594346540377921 : Rat) / 165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001)
def q11EdgeS001G016082E0LogP5 : Rat := ((7071092569676955152705992903622999989031669198691933228939146998261334980086702182961944340084492645720564287168401 : Rat) / 592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249)
def q11EdgeS001G016082E0LogP6 : Rat := ((659756727370006758832174565517721441263159119616306807455738468008101511326614122462882699574447328293226280939233539888433987388123181281 : Rat) / 2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001)
theorem q11EdgeS001G016082E0LogH6_exact : hsum (q11EdgeS001G016082E0LogY ^ 2) 6 0 = q11EdgeS001G016082E0LogH6 := by
  have hBridge1 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt2 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge6 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge8 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082E0LogH5_exact : hsum (q11EdgeS001G016082E0LogY ^ 2) 5 1 = q11EdgeS001G016082E0LogH5 := by
  have hBridge1 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt2 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge6 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge8 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93303364489845439820881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3585596972661959083783249 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH6)) = q11EdgeS001G016082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 5 0 q11EdgeS001G016082E0LogH6 q11EdgeS001G016082E0LogH5 q11EdgeS001G016082E0LogH6_exact hBridge32
theorem q11EdgeS001G016082E0LogH4_exact : hsum (q11EdgeS001G016082E0LogY ^ 2) 4 2 = q11EdgeS001G016082E0LogH4 := by
  have hBridge1 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt2 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge6 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge8 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogH4 = N3.frac (40281296979690158880003668) (354974100293533949294541651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39441566699281549921615739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93303364489845439820881 : Int) * (1 : Int) * (39441566699281549921615739 : Int) = (93303364489845439820881 : Int) * 3585596972661959083783249 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH5) = N3.frac (93303364489845439820881) (39441566699281549921615739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39441566699281549921615739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354974100293533949294541651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39441566699281549921615739 + (93303364489845439820881 : Int) * 9) * (354974100293533949294541651 : Int) = (40281296979690158880003668 : Int) * 9 * 39441566699281549921615739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH5)) = N3.frac (40281296979690158880003668) (354974100293533949294541651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354974100293533949294541651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354974100293533949294541651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40281296979690158880003668 : Int) * 354974100293533949294541651 = (40281296979690158880003668 : Int) * 354974100293533949294541651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH5)) = q11EdgeS001G016082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 4 1 q11EdgeS001G016082E0LogH5 q11EdgeS001G016082E0LogH4 q11EdgeS001G016082E0LogH5_exact hBridge32
theorem q11EdgeS001G016082E0LogH3_exact : hsum (q11EdgeS001G016082E0LogY ^ 2) 3 3 = q11EdgeS001G016082E0LogH3 := by
  have hBridge1 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt2 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge6 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge8 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogH3 = N3.frac (1299102723125436157924195613981629573144792287544655) (8909558415701285789767606670570719627165865406228693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E0LogH4 = N3.frac (40281296979690158880003668) (354974100293533949294541651) := rfl
  have hInt19 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354974100293533949294541651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1272794059385897969966800952938674232452266486604099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93303364489845439820881 : Int) * (40281296979690158880003668 : Int) * (1272794059385897969966800952938674232452266486604099 : Int) = (3758380534219741136770665863279334384646542991508 : Int) * 3585596972661959083783249 * 354974100293533949294541651 := rfl
  have hBridge23 : ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH4) = N3.frac (3758380534219741136770665863279334384646542991508) (1272794059385897969966800952938674232452266486604099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1272794059385897969966800952938674232452266486604099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8909558415701285789767606670570719627165865406228693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1272794059385897969966800952938674232452266486604099 + (3758380534219741136770665863279334384646542991508 : Int) * 7) * (8909558415701285789767606670570719627165865406228693 : Int) = (1299102723125436157924195613981629573144792287544655 : Int) * 7 * 1272794059385897969966800952938674232452266486604099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH4)) = N3.frac (1299102723125436157924195613981629573144792287544655) (8909558415701285789767606670570719627165865406228693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8909558415701285789767606670570719627165865406228693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8909558415701285789767606670570719627165865406228693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1299102723125436157924195613981629573144792287544655 : Int) * 8909558415701285789767606670570719627165865406228693 = (1299102723125436157924195613981629573144792287544655 : Int) * 8909558415701285789767606670570719627165865406228693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH4)) = q11EdgeS001G016082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 3 2 q11EdgeS001G016082E0LogH4 q11EdgeS001G016082E0LogH3 q11EdgeS001G016082E0LogH4_exact hBridge32
theorem q11EdgeS001G016082E0LogH2_exact : hsum (q11EdgeS001G016082E0LogY ^ 2) 2 4 = q11EdgeS001G016082E0LogH2 := by
  have hBridge1 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt2 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge6 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge8 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogH2 = N3.frac (32552138957521027371485548609967053702242114128012410620825281011984181268832) (159730428415467053550341588622702429476661303752499076453921005100658682817785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E0LogH3 = N3.frac (1299102723125436157924195613981629573144792287544655) (8909558415701285789767606670570719627165865406228693) := rfl
  have hInt19 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8909558415701285789767606670570719627165865406228693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31946085683093410710068317724540485895332260750499815290784201020131736563557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93303364489845439820881 : Int) * (1299102723125436157924195613981629573144792287544655 : Int) * (31946085683093410710068317724540485895332260750499815290784201020131736563557 : Int) = (121210654885523332283446177085313561381970675502519066008215998370488941055 : Int) * 3585596972661959083783249 * 8909558415701285789767606670570719627165865406228693 := rfl
  have hBridge23 : ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH3) = N3.frac (121210654885523332283446177085313561381970675502519066008215998370488941055) (31946085683093410710068317724540485895332260750499815290784201020131736563557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31946085683093410710068317724540485895332260750499815290784201020131736563557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159730428415467053550341588622702429476661303752499076453921005100658682817785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31946085683093410710068317724540485895332260750499815290784201020131736563557 + (121210654885523332283446177085313561381970675502519066008215998370488941055 : Int) * 5) * (159730428415467053550341588622702429476661303752499076453921005100658682817785 : Int) = (32552138957521027371485548609967053702242114128012410620825281011984181268832 : Int) * 5 * 31946085683093410710068317724540485895332260750499815290784201020131736563557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH3)) = N3.frac (32552138957521027371485548609967053702242114128012410620825281011984181268832) (159730428415467053550341588622702429476661303752499076453921005100658682817785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159730428415467053550341588622702429476661303752499076453921005100658682817785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159730428415467053550341588622702429476661303752499076453921005100658682817785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32552138957521027371485548609967053702242114128012410620825281011984181268832 : Int) * 159730428415467053550341588622702429476661303752499076453921005100658682817785 = (32552138957521027371485548609967053702242114128012410620825281011984181268832 : Int) * 159730428415467053550341588622702429476661303752499076453921005100658682817785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH3)) = q11EdgeS001G016082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 2 3 q11EdgeS001G016082E0LogH3 q11EdgeS001G016082E0LogH2 q11EdgeS001G016082E0LogH3_exact hBridge32
theorem q11EdgeS001G016082E0LogH1_exact : hsum (q11EdgeS001G016082E0LogY ^ 2) 1 5 = q11EdgeS001G016082E0LogH1 := by
  have hBridge1 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt2 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge6 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge8 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogH1 = N3.frac (193946870942243159519944689027505172535745139265398169129056841049101465636710527469651383877888842147) (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E0LogH2 = N3.frac (32552138957521027371485548609967053702242114128012410620825281011984181268832) (159730428415467053550341588622702429476661303752499076453921005100658682817785) := rfl
  have hInt19 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159730428415467053550341588622702429476661303752499076453921005100658682817785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93303364489845439820881 : Int) * (32552138957521027371485548609967053702242114128012410620825281011984181268832 : Int) * (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 : Int) = (3037224086077681779253001746800623150325423415425213234146877540186826389615246987933174761388080992 : Int) * 3585596972661959083783249 * 159730428415467053550341588622702429476661303752499076453921005100658682817785 := rfl
  have hBridge23 : ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH2) = N3.frac (3037224086077681779253001746800623150325423415425213234146877540186826389615246987933174761388080992) (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 + (3037224086077681779253001746800623150325423415425213234146877540186826389615246987933174761388080992 : Int) * 3) * (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 : Int) = (193946870942243159519944689027505172535745139265398169129056841049101465636710527469651383877888842147 : Int) * 3 * 572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH2)) = N3.frac (193946870942243159519944689027505172535745139265398169129056841049101465636710527469651383877888842147) (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193946870942243159519944689027505172535745139265398169129056841049101465636710527469651383877888842147 : Int) * 572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 = (193946870942243159519944689027505172535745139265398169129056841049101465636710527469651383877888842147 : Int) * 572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH2)) = q11EdgeS001G016082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 1 4 q11EdgeS001G016082E0LogH2 q11EdgeS001G016082E0LogH1 q11EdgeS001G016082E0LogH2_exact hBridge32
theorem q11EdgeS001G016082E0LogH0_exact : hsum (q11EdgeS001G016082E0LogY ^ 2) 0 6 = q11EdgeS001G016082E0LogH0 := by
  have hBridge1 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt2 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge6 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge8 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082E0LogH0 = N3.frac (2071671051049481021096531522959519208635160996059606362094356020296125877457257516095967414647710029241565799197531964780149292) (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082E0LogH1 = N3.frac (193946870942243159519944689027505172535745139265398169129056841049101465636710527469651383877888842147) (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465) := rfl
  have hInt19 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93303364489845439820881 : Int) * (193946870942243159519944689027505172535745139265398169129056841049101465636710527469651383877888842147 : Int) * (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 : Int) = (18095895591189126787786210065933963607273902329240432451072062749232866353715130834718225080683910002816962431764188163471507 : Int) * 3585596972661959083783249 * 572728940568496433222075061842113648156259147549918867684729890526743917741285841445154627349502283465 := rfl
  have hBridge23 : ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH1) = N3.frac (18095895591189126787786210065933963607273902329240432451072062749232866353715130834718225080683910002816962431764188163471507) (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 + (18095895591189126787786210065933963607273902329240432451072062749232866353715130834718225080683910002816962431764188163471507 : Int) * 1) * (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 : Int) = (2071671051049481021096531522959519208635160996059606362094356020296125877457257516095967414647710029241565799197531964780149292 : Int) * 1 * 2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH1)) = N3.frac (2071671051049481021096531522959519208635160996059606362094356020296125877457257516095967414647710029241565799197531964780149292) (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2071671051049481021096531522959519208635160996059606362094356020296125877457257516095967414647710029241565799197531964780149292 : Int) * 2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 = (2071671051049481021096531522959519208635160996059606362094356020296125877457257516095967414647710029241565799197531964780149292 : Int) * 2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082E0LogY ^ 2) * q11EdgeS001G016082E0LogH1)) = q11EdgeS001G016082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 0 5 q11EdgeS001G016082E0LogH1 q11EdgeS001G016082E0LogH0 q11EdgeS001G016082E0LogH1_exact hBridge32
theorem q11EdgeS001G016082E0LogP0_exact : (q11EdgeS001G016082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082E0LogP0 := by
  have hBridge1 : q11EdgeS001G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082E0LogP1_exact : (q11EdgeS001G016082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082E0LogP1 := by
  have hBridge1 : q11EdgeS001G016082E0LogP1 = N3.frac (93303364489845439820881) (3585596972661959083783249) := rfl
  have hBridge2 : q11EdgeS001G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt4 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge8 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge10 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93303364489845439820881 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1 * 3585596972661959083783249 := rfl
  have hBridge15 : (q11EdgeS001G016082E0LogP0 * (q11EdgeS001G016082E0LogY ^ 2)) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93303364489845439820881 : Int) * 3585596972661959083783249 = (93303364489845439820881 : Int) * 3585596972661959083783249 := rfl
  have hBridge19 : (q11EdgeS001G016082E0LogP0 * (q11EdgeS001G016082E0LogY ^ 2)) = q11EdgeS001G016082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 0 q11EdgeS001G016082E0LogP0 q11EdgeS001G016082E0LogP1 q11EdgeS001G016082E0LogP0_exact hBridge19
theorem q11EdgeS001G016082E0LogP2_exact : (q11EdgeS001G016082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082E0LogP2 := by
  have hBridge1 : q11EdgeS001G016082E0LogP2 = N3.frac (8705517825124950990644064400680349297363616161) (12856505650362605757240413666047214469214812996001) := rfl
  have hBridge2 : q11EdgeS001G016082E0LogP1 = N3.frac (93303364489845439820881) (3585596972661959083783249) := rfl
  have hBridge3 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt4 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge8 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge10 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge9.trans hBridge8
  have hInt11 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12856505650362605757240413666047214469214812996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93303364489845439820881 : Int) * (93303364489845439820881 : Int) * (12856505650362605757240413666047214469214812996001 : Int) = (8705517825124950990644064400680349297363616161 : Int) * 3585596972661959083783249 * 3585596972661959083783249 := rfl
  have hBridge15 : (q11EdgeS001G016082E0LogP1 * (q11EdgeS001G016082E0LogY ^ 2)) = N3.frac (8705517825124950990644064400680349297363616161) (12856505650362605757240413666047214469214812996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12856505650362605757240413666047214469214812996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12856505650362605757240413666047214469214812996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8705517825124950990644064400680349297363616161 : Int) * 12856505650362605757240413666047214469214812996001 = (8705517825124950990644064400680349297363616161 : Int) * 12856505650362605757240413666047214469214812996001 := rfl
  have hBridge19 : (q11EdgeS001G016082E0LogP1 * (q11EdgeS001G016082E0LogY ^ 2)) = q11EdgeS001G016082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 1 q11EdgeS001G016082E0LogP1 q11EdgeS001G016082E0LogP2 q11EdgeS001G016082E0LogP1_exact hBridge19
theorem q11EdgeS001G016082E0LogP3_exact : (q11EdgeS001G016082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082E0LogP3 := by
  have hBridge1 : q11EdgeS001G016082E0LogP3 = N3.frac (812254102710479855679074760888041991385489548561373516581682276857841) (46098247738951530606159188635700556847521299784271017735619337691387787249) := rfl
  have hBridge2 : q11EdgeS001G016082E0LogP2 = N3.frac (8705517825124950990644064400680349297363616161) (12856505650362605757240413666047214469214812996001) := rfl
  have hBridge3 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt4 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge8 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge10 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge9.trans hBridge8
  have hInt11 : (12856505650362605757240413666047214469214812996001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46098247738951530606159188635700556847521299784271017735619337691387787249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8705517825124950990644064400680349297363616161 : Int) * (93303364489845439820881 : Int) * (46098247738951530606159188635700556847521299784271017735619337691387787249 : Int) = (812254102710479855679074760888041991385489548561373516581682276857841 : Int) * 12856505650362605757240413666047214469214812996001 * 3585596972661959083783249 := rfl
  have hBridge15 : (q11EdgeS001G016082E0LogP2 * (q11EdgeS001G016082E0LogY ^ 2)) = N3.frac (812254102710479855679074760888041991385489548561373516581682276857841) (46098247738951530606159188635700556847521299784271017735619337691387787249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46098247738951530606159188635700556847521299784271017735619337691387787249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46098247738951530606159188635700556847521299784271017735619337691387787249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812254102710479855679074760888041991385489548561373516581682276857841 : Int) * 46098247738951530606159188635700556847521299784271017735619337691387787249 = (812254102710479855679074760888041991385489548561373516581682276857841 : Int) * 46098247738951530606159188635700556847521299784271017735619337691387787249 := rfl
  have hBridge19 : (q11EdgeS001G016082E0LogP2 * (q11EdgeS001G016082E0LogY ^ 2)) = q11EdgeS001G016082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 2 q11EdgeS001G016082E0LogP2 q11EdgeS001G016082E0LogP3 q11EdgeS001G016082E0LogP2_exact hBridge19
theorem q11EdgeS001G016082E0LogP4_exact : (q11EdgeS001G016082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082E0LogP4 := by
  have hBridge1 : q11EdgeS001G016082E0LogP4 = N3.frac (75786040603568256777622234491204378940242723580813653633050611995552703008160594346540377921) (165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001) := rfl
  have hBridge2 : q11EdgeS001G016082E0LogP3 = N3.frac (812254102710479855679074760888041991385489548561373516581682276857841) (46098247738951530606159188635700556847521299784271017735619337691387787249) := rfl
  have hBridge3 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt4 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge8 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge10 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge9.trans hBridge8
  have hInt11 : (46098247738951530606159188635700556847521299784271017735619337691387787249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (812254102710479855679074760888041991385489548561373516581682276857841 : Int) * (93303364489845439820881 : Int) * (165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001 : Int) = (75786040603568256777622234491204378940242723580813653633050611995552703008160594346540377921 : Int) * 46098247738951530606159188635700556847521299784271017735619337691387787249 * 3585596972661959083783249 := rfl
  have hBridge15 : (q11EdgeS001G016082E0LogP3 * (q11EdgeS001G016082E0LogY ^ 2)) = N3.frac (75786040603568256777622234491204378940242723580813653633050611995552703008160594346540377921) (165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75786040603568256777622234491204378940242723580813653633050611995552703008160594346540377921 : Int) * 165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001 = (75786040603568256777622234491204378940242723580813653633050611995552703008160594346540377921 : Int) * 165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001 := rfl
  have hBridge19 : (q11EdgeS001G016082E0LogP3 * (q11EdgeS001G016082E0LogY ^ 2)) = q11EdgeS001G016082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 3 q11EdgeS001G016082E0LogP3 q11EdgeS001G016082E0LogP4 q11EdgeS001G016082E0LogP3_exact hBridge19
theorem q11EdgeS001G016082E0LogP5_exact : (q11EdgeS001G016082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082E0LogP5 := by
  have hBridge1 : q11EdgeS001G016082E0LogP5 = N3.frac (7071092569676955152705992903622999989031669198691933228939146998261334980086702182961944340084492645720564287168401) (592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249) := rfl
  have hBridge2 : q11EdgeS001G016082E0LogP4 = N3.frac (75786040603568256777622234491204378940242723580813653633050611995552703008160594346540377921) (165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001) := rfl
  have hBridge3 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt4 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge8 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge10 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge9.trans hBridge8
  have hInt11 : (165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75786040603568256777622234491204378940242723580813653633050611995552703008160594346540377921 : Int) * (93303364489845439820881 : Int) * (592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249 : Int) = (7071092569676955152705992903622999989031669198691933228939146998261334980086702182961944340084492645720564287168401 : Int) * 165289737537805608433499296346930345788242178225084810298623345029363324023459117300188925641992001 * 3585596972661959083783249 := rfl
  have hBridge15 : (q11EdgeS001G016082E0LogP4 * (q11EdgeS001G016082E0LogY ^ 2)) = N3.frac (7071092569676955152705992903622999989031669198691933228939146998261334980086702182961944340084492645720564287168401) (592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7071092569676955152705992903622999989031669198691933228939146998261334980086702182961944340084492645720564287168401 : Int) * 592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249 = (7071092569676955152705992903622999989031669198691933228939146998261334980086702182961944340084492645720564287168401 : Int) * 592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249 := rfl
  have hBridge19 : (q11EdgeS001G016082E0LogP4 * (q11EdgeS001G016082E0LogY ^ 2)) = q11EdgeS001G016082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 4 q11EdgeS001G016082E0LogP4 q11EdgeS001G016082E0LogP5 q11EdgeS001G016082E0LogP4_exact hBridge19
theorem q11EdgeS001G016082E0LogP6_exact : (q11EdgeS001G016082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082E0LogP6 := by
  have hBridge1 : q11EdgeS001G016082E0LogP6 = N3.frac (659756727370006758832174565517721441263159119616306807455738468008101511326614122462882699574447328293226280939233539888433987388123181281) (2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001) := rfl
  have hBridge2 : q11EdgeS001G016082E0LogP5 = N3.frac (7071092569676955152705992903622999989031669198691933228939146998261334980086702182961944340084492645720564287168401) (592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249) := rfl
  have hBridge3 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hInt4 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge8 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge10 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge9.trans hBridge8
  have hInt11 : (592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7071092569676955152705992903622999989031669198691933228939146998261334980086702182961944340084492645720564287168401 : Int) * (93303364489845439820881 : Int) * (2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001 : Int) = (659756727370006758832174565517721441263159119616306807455738468008101511326614122462882699574447328293226280939233539888433987388123181281 : Int) * 592662382527645568343072240373329075044123259373842981138032888180921503925986258372654888763932501944804859095459675791249 * 3585596972661959083783249 := rfl
  have hBridge15 : (q11EdgeS001G016082E0LogP5 * (q11EdgeS001G016082E0LogY ^ 2)) = N3.frac (659756727370006758832174565517721441263159119616306807455738468008101511326614122462882699574447328293226280939233539888433987388123181281) (2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (659756727370006758832174565517721441263159119616306807455738468008101511326614122462882699574447328293226280939233539888433987388123181281 : Int) * 2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001 = (659756727370006758832174565517721441263159119616306807455738468008101511326614122462882699574447328293226280939233539888433987388123181281 : Int) * 2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001 := rfl
  have hBridge19 : (q11EdgeS001G016082E0LogP5 * (q11EdgeS001G016082E0LogY ^ 2)) = q11EdgeS001G016082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0LogY ^ 2) 5 q11EdgeS001G016082E0LogP5 q11EdgeS001G016082E0LogP6 q11EdgeS001G016082E0LogP5_exact hBridge19
def q11EdgeS001G016082E0LogPositive : QI := ⟨((964257229197 : Rat) / 549755813888), ((964257229311 : Rat) / 549755813888)⟩
theorem q11EdgeS001G016082E0LogPositive_exact : logPos q11EdgeS001G016082E0LogArgument q11EdgeS001G016082E0LogK = q11EdgeS001G016082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082E0LogArgument q11EdgeS001G016082E0LogK q11EdgeS001G016082E0LogDown q11EdgeS001G016082E0LogUp q11EdgeS001G016082E0LogY q11EdgeS001G016082E0LogH0 q11EdgeS001G016082E0LogP6 q11EdgeS001G016082E0LogPositive
    q11EdgeS001G016082E0LogDown_exact q11EdgeS001G016082E0LogUp_exact q11EdgeS001G016082E0LogY_exact q11EdgeS001G016082E0LogH0_exact q11EdgeS001G016082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E0LogDown = N3.frac (794055633417) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082E0LogUp = N3.frac (397027816709) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082E0LogY = N3.frac (-305455994359) (1893567261193) := rfl
  have hBridge7 : q11EdgeS001G016082E0LogH0 = N3.frac (2071671051049481021096531522959519208635160996059606362094356020296125877457257516095967414647710029241565799197531964780149292) (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785) := rfl
  have hBridge8 : q11EdgeS001G016082E0LogP6 = N3.frac (659756727370006758832174565517721441263159119616306807455738468008101511326614122462882699574447328293226280939233539888433987388123181281) (2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794055633417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794055633416 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893567261193 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893567261192 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305455994359 : Int) * 1 < (0 : Int) * 1893567261193 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305455994358 rfl
  have hBridge16 : q11EdgeS001G016082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082E0LogY) = N3.frac (305455994359) (1893567261193) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305455994359) (1893567261193))
  have hInt18 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305455994359 : Int) * (2071671051049481021096531522959519208635160996059606362094356020296125877457257516095967414647710029241565799197531964780149292 : Int) * (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 : Int) = (-632804340883073875809939692871588578378213881301439942167654123961311115534137977100220174311278728664279447808008650560607468812329843828 : Int) * 1893567261193 * 2053575155458291894308745312893585245027887093730365929643283957546893011103542385261249189567026119238748836765767776616677785 := rfl
  have hBridge22 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0) = N3.frac (-632804340883073875809939692871588578378213881301439942167654123961311115534137977100220174311278728664279447808008650560607468812329843828) (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-632804340883073875809939692871588578378213881301439942167654123961311115534137977100220174311278728664279447808008650560607468812329843828 : Int) * (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 : Int) = (-1265608681766147751619879385743177156756427762602879884335308247922622231068275954200440348622557457328558895616017301121214937624659687656 : Int) * 1 * 3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) = N3.frac (-1265608681766147751619879385743177156756427762602879884335308247922622231068275954200440348622557457328558895616017301121214937624659687656) (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4023922163146980151088040414956431993995248447005120563692812122460745201337695693163581739761684164835888519355729071750900240063299624720611936615411423945193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305455994359 : Int) * (659756727370006758832174565517721441263159119616306807455738468008101511326614122462882699574447328293226280939233539888433987388123181281 : Int) * (4023922163146980151088040414956431993995248447005120563692812122460745201337695693163581739761684164835888519355729071750900240063299624720611936615411423945193 : Int) = (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879 : Int) * 1893567261193 * 2125048444601749903870936583281654674437196606579237651185298590659348420864169898603246367244441715111439745334306981821745276029940183068486988001 := rfl
  have hBridge32 : ((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) = N3.frac (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879) (4023922163146980151088040414956431993995248447005120563692812122460745201337695693163581739761684164835888519355729071750900240063299624720611936615411423945193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893567261193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305455994359 : Int) * (-305455994359 : Int) * (3585596972661959083783249 : Int) = (93303364489845439820881 : Int) * 1893567261193 * 1893567261193 := rfl
  have hBridge37 : (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) = N3.frac (93303364489845439820881) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082E0LogY ^ 2) = (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogY) := pow_two q11EdgeS001G016082E0LogY
  have hBridge39 : (q11EdgeS001G016082E0LogY ^ 2) = N3.frac (93303364489845439820881) (3585596972661959083783249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3585596972661959083783249 - (93303364489845439820881 : Int) * 1) * (3585596972661959083783249 : Int) = (3492293608172113643962368 : Int) * 1 * 3585596972661959083783249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2)) = N3.frac (3492293608172113643962368) (3585596972661959083783249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4023922163146980151088040414956431993995248447005120563692812122460745201337695693163581739761684164835888519355729071750900240063299624720611936615411423945193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3585596972661959083783249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3919212827678042037376666312788985864015269544579425267660396669300730599625018036371395758868192532941475801366709516686623870881658113136151152739101731454976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3492293608172113643962368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879 : Int) * 3585596972661959083783249 * (3919212827678042037376666312788985864015269544579425267660396669300730599625018036371395758868192532941475801366709516686623870881658113136151152739101731454976 : Int) = (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879 : Int) * 4023922163146980151088040414956431993995248447005120563692812122460745201337695693163581739761684164835888519355729071750900240063299624720611936615411423945193 * (3492293608172113643962368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))) = N3.frac (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879) (3919212827678042037376666312788985864015269544579425267660396669300730599625018036371395758868192532941475801366709516686623870881658113136151152739101731454976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3919212827678042037376666312788985864015269544579425267660396669300730599625018036371395758868192532941475801366709516686623870881658113136151152739101731454976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879 : Int) * (1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488 : Int) = (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879 : Int) * 1 * 3919212827678042037376666312788985864015269544579425267660396669300730599625018036371395758868192532941475801366709516686623870881658113136151152739101731454976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2)))) = N3.frac (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879) (1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G016082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G016082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G016082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397027816709 : Int) * 1099511627776 - (794055633417 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G016082E0LogUp - q11EdgeS001G016082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794055633417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794055633417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794055633417 : Int) = (1 : Int) * 1099511627776 * (794055633417 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082E0LogUp - q11EdgeS001G016082E0LogDown) / q11EdgeS001G016082E0LogDown) = N3.frac (1) (794055633417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1265608681766147751619879385743177156756427762602879884335308247922622231068275954200440348622557457328558895616017301121214937624659687656 : Int) * 1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488 - (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879 : Int) * 3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505) * (754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880 : Int) = (-245548728398646229492677973670253245408076895743338827429900582379085569263497784007717281137700852005595439379839782727973984710044047453403873135561168829317271 : Int) * 3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 * 1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) = N3.frac (-245548728398646229492677973670253245408076895743338827429900582379085569263497784007717281137700852005595439379839782727973984710044047453403873135561168829317271) (754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-245548728398646229492677973670253245408076895743338827429900582379085569263497784007717281137700852005595439379839782727973984710044047453403873135561168829317271 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880) * (71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 : Int) = (126198078134423305443578507131465104147259791434065135589454146254312836932696910005777190936882317716931578052280272440049884572438410767811413654524017439236363953040500140313 : Int) * 754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) + ((q11EdgeS001G016082E0LogK : Rat) * L2.lo)) = N3.frac (126198078134423305443578507131465104147259791434065135589454146254312836932696910005777190936882317716931578052280272440049884572438410767811413654524017439236363953040500140313) (71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (83827607703113676910556473912431086535882154147948818224958484315598960047535108000165964842458562510137121307010175773575010571635465197634344100253009256120320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1265608681766147751619879385743177156756427762602879884335308247922622231068275954200440348622557457328558895616017301121214937624659687656 : Int) * 1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488 + (201526647193845085431632587512484396477012881876038018422613348626061957210081617997592033068091074811678347968485069381945093540970431604966270393879 : Int) * 3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505) * (83827607703113676910556473912431086535882154147948818224958484315598960047535108000165964842458562510137121307010175773575010571635465197634344100253009256120320 : Int) = (-27283192027052301239268584209766239224829323384004323153927923132630365646825564106217159475506109615907256863871939421360053476216258380761848977748571180670049 : Int) * 3888582682775146987048162686084082042285931984982641495012312534958464281901927692999534077682324518108813080914569512825895581149015697505 * 1959606413839021018688333156394492932007634772289712633830198334650365299812509018185697879434096266470737900683354758343311935440829056568075576369550865727488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) = N3.frac (-27283192027052301239268584209766239224829323384004323153927923132630365646825564106217159475506109615907256863871939421360053476216258380761848977748571180670049) (83827607703113676910556473912431086535882154147948818224958484315598960047535108000165964842458562510137121307010175773575010571635465197634344100253009256120320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (83827607703113676910556473912431086535882154147948818224958484315598960047535108000165964842458562510137121307010175773575010571635465197634344100253009256120320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794055633417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27283192027052301239268584209766239224829323384004323153927923132630365646825564106217159475506109615907256863871939421360053476216258380761848977748571180670049 : Int) * 794055633417 + (1 : Int) * 83827607703113676910556473912431086535882154147948818224958484315598960047535108000165964842458562510137121307010175773575010571635465197634344100253009256120320) * (754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880 : Int) = (-245548728242520590736688443021067933613622494111701900487388311096498795279102470296589292289572282073440406116107611267865436858425991257942383077518496498941801 : Int) * 83827607703113676910556473912431086535882154147948818224958484315598960047535108000165964842458562510137121307010175773575010571635465197634344100253009256120320 * 794055633417 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) + ((q11EdgeS001G016082E0LogUp - q11EdgeS001G016082E0LogDown) / q11EdgeS001G016082E0LogDown)) = N3.frac (-245548728242520590736688443021067933613622494111701900487388311096498795279102470296589292289572282073440406116107611267865436858425991257942383077518496498941801) (754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-245548728242520590736688443021067933613622494111701900487388311096498795279102470296589292289572282073440406116107611267865436858425991257942383077518496498941801 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880) * (71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 : Int) = (126198078149312606625205101298904505875988984780782261127229289824696041590868486771567096558354868857541272944637006968389485147590553382304594439081057643352383897298887825127 : Int) * 754448469328023092195008265211879778822939387331539364024626358840390640427815972001493683582127062591234091763091581962175095144719186778709096902277083305082880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) + ((q11EdgeS001G016082E0LogUp - q11EdgeS001G016082E0LogDown) / q11EdgeS001G016082E0LogDown)) + ((q11EdgeS001G016082E0LogK : Rat) * L2.hi)) = N3.frac (126198078149312606625205101298904505875988984780782261127229289824696041590868486771567096558354868857541272944637006968389485147590553382304594439081057643352383897298887825127) (71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928514458394 : Int) * 71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 ≤ (126198078134423305443578507131465104147259791434065135589454146254312836932696910005777190936882317716931578052280272440049884572438410767811413654524017439236363953040500140313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263309889101672076458871043474943066572116171055515593837362708576527524182405620368451948020304358299824109878206502102926017763505301080569417603553347130333728703028133888 rfl
  have hInt115 : (126198078134423305443578507131465104147259791434065135589454146254312836932696910005777190936882317716931578052280272440049884572438410767811413654524017439236363953040500140313 : Int) * 1099511627776 < ((1928514458394 : Int)+1) * 71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71686502935912737198120011670975872021980300375912883837832478947191928021988398594251535881390922161402523813695438323086196672887357085499811680407185340869666271296971866111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) + ((q11EdgeS001G016082E0LogK : Rat) * L2.lo))) = N3.frac (1928514458394) 1099511627776 := root129_rdn_cert (1928514458394 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928514458622 : Int)-1) * 71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 < (126198078149312606625205101298904505875988984780782261127229289824696041590868486771567096558354868857541272944637006968389485147590553382304594439081057643352383897298887825127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38615577268207543199296587457763678505549405864116329148921084646713148193610489196328817386842972567733127589238662091370220155511397227490098117446255241150962199816203927551 rfl
  have hInt119 : (126198078149312606625205101298904505875988984780782261127229289824696041590868486771567096558354868857541272944637006968389485147590553382304594439081057643352383897298887825127 : Int) * 1099511627776 ≤ (1928514458622 : Int) * 71949812825014409274578882714450815088552416546968399431669841655768455546170804214619987829411226519702347923573644825189122690650862386580381098010738688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33334235556806866075282295256687136583003010682852070282748757009055307352560315018291170442568253951969220334334982733818902535139465159090282980564483446849037800183796072448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) + ((q11EdgeS001G016082E0LogUp - q11EdgeS001G016082E0LogDown) / q11EdgeS001G016082E0LogDown)) + ((q11EdgeS001G016082E0LogK : Rat) * L2.hi))) = N3.frac (1928514458622) 1099511627776 := root129_rup_cert (1928514458622 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082E0LogPositive.lo = N3.frac (964257229197) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G016082E0LogPositive.hi = N3.frac (964257229311) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928514458394 : Int) * 549755813888 = (964257229197 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) + ((q11EdgeS001G016082E0LogK : Rat) * L2.lo))) = q11EdgeS001G016082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928514458622 : Int) * 549755813888 = (964257229311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082E0LogY * q11EdgeS001G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082E0LogY) * q11EdgeS001G016082E0LogP6) / ((1 : Rat) - (q11EdgeS001G016082E0LogY ^ 2))))) + ((q11EdgeS001G016082E0LogUp - q11EdgeS001G016082E0LogDown) / q11EdgeS001G016082E0LogDown)) + ((q11EdgeS001G016082E0LogK : Rat) * L2.hi))) = q11EdgeS001G016082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082E0LogValue : QI := ⟨((964257229197 : Rat) / 549755813888), ((964257229311 : Rat) / 549755813888)⟩
theorem q11EdgeS001G016082E0LogValue_exact : logI q11EdgeS001G016082E0LogArgument = q11EdgeS001G016082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082E0LogArgument q11EdgeS001G016082E0LogK q11EdgeS001G016082E0LogPositive q11EdgeS001G016082E0LogValue q11EdgeS001G016082E0LogK_exact q11EdgeS001G016082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E0LogArgument = N3.frac (35395887198509842410803690122460111714561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (35395887198509842410803690122460111714561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35395887198509842410803690122460111714560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082E0LogPositive.lo = N3.frac (964257229197) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G016082E0LogPositive.hi = N3.frac (964257229311) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G016082E0LogValue.lo = N3.frac (964257229197) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G016082E0LogValue.hi = N3.frac (964257229311) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (964257229197 : Int) * 549755813888 = (964257229197 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G016082E0LogPositive.lo = q11EdgeS001G016082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964257229311 : Int) * 549755813888 = (964257229311 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G016082E0LogPositive.hi = q11EdgeS001G016082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082E0AtanMagnitude : Rat := ((187977936182507134081 : Rat) / 7757751418750000000)
def q11EdgeS001G016082E0AtanReduced : Rat := ((7757751418750000000 : Rat) / 187977936182507134081)
def q11EdgeS001G016082E0AtanRatio : Rat := ((7757751418750000000 : Rat) / 187977936182507134081)
def q11EdgeS001G016082E0AtanDown : Rat := ((45376271617 : Rat) / 1099511627776)
def q11EdgeS001G016082E0AtanUp : Rat := ((22688135809 : Rat) / 549755813888)
def q11EdgeS001G016082E0AtanIndex : Nat := 0
theorem q11EdgeS001G016082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082E0AtanArgument = q11EdgeS001G016082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082E0AtanArgument = N3.frac (187977936182507134081) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (187977936182507134081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187977936182507134081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082E0AtanMagnitude = N3.frac (187977936182507134081) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187977936182507134081 : Int) * 7757751418750000000 = (187977936182507134081 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082E0AtanArgument = q11EdgeS001G016082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082E0AtanMagnitude = q11EdgeS001G016082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G016082E0AtanMagnitude = N3.frac (187977936182507134081) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (187977936182507134081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180220184763757134080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (187977936182507134081 : Int) = (7757751418750000000 : Int) * 1 * (187977936182507134081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082E0AtanMagnitude) = N3.frac (7757751418750000000) (187977936182507134081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082E0AtanReduced = N3.frac (7757751418750000000) (187977936182507134081) := rfl
  have hInt14 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 187977936182507134081 = (7757751418750000000 : Int) * 187977936182507134081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082E0AtanMagnitude) = q11EdgeS001G016082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082E0AtanIndex_exact : atIdx q11EdgeS001G016082E0AtanReduced = q11EdgeS001G016082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G016082E0AtanReduced = N3.frac (7757751418750000000) (187977936182507134081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187977936182507134081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187977936182507134080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7757751418750000000 : Int) * 8 < (1 : Int) * 187977936182507134081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125915924832507134080 rfl
  have hBridge13 : q11EdgeS001G016082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082E0AtanIndex]
theorem q11EdgeS001G016082E0AtanRatio_exact : (q11EdgeS001G016082E0AtanReduced - (q11EdgeS001G016082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082E0AtanReduced * ((q11EdgeS001G016082E0AtanIndex : Rat) / 4)) = q11EdgeS001G016082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G016082E0AtanReduced = N3.frac (7757751418750000000) (187977936182507134081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 1 - (0 : Int) * 187977936182507134081) * (187977936182507134081 : Int) = (7757751418750000000 : Int) * 187977936182507134081 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082E0AtanReduced - ((q11EdgeS001G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (7757751418750000000) (187977936182507134081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187977936182507134081 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082E0AtanReduced * ((q11EdgeS001G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082E0AtanReduced * ((q11EdgeS001G016082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7757751418750000000 : Int) * 1 * (187977936182507134081 : Int) = (7757751418750000000 : Int) * 187977936182507134081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082E0AtanReduced - ((q11EdgeS001G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082E0AtanReduced * ((q11EdgeS001G016082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7757751418750000000) (187977936182507134081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082E0AtanRatio = N3.frac (7757751418750000000) (187977936182507134081) := rfl
  have hInt35 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187977936182507134081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7757751418750000000 : Int) * 187977936182507134081 = (7757751418750000000 : Int) * 187977936182507134081 := rfl
  have hBridge38 : ((q11EdgeS001G016082E0AtanReduced - ((q11EdgeS001G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082E0AtanReduced * ((q11EdgeS001G016082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082E0AtanDown_exact : rdn q11EdgeS001G016082E0AtanRatio = q11EdgeS001G016082E0AtanDown := by
  have hBridge1 : q11EdgeS001G016082E0AtanRatio = N3.frac (7757751418750000000) (187977936182507134081) := rfl
  have hInt2 : 0 < (187977936182507134081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45376271617 : Int) * 187977936182507134081 ≤ (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90850107100306321023 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 < ((45376271617 : Int)+1) * 187977936182507134081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97127829082200813057 rfl
  have hBridge5 : (rdn q11EdgeS001G016082E0AtanRatio) = N3.frac (45376271617) 1099511627776 := root129_rdn_cert (45376271617 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45376271617 : Int) * 1099511627776 = (45376271617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082E0AtanRatio) = q11EdgeS001G016082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082E0AtanUp_exact : rup q11EdgeS001G016082E0AtanRatio = q11EdgeS001G016082E0AtanUp := by
  have hBridge1 : q11EdgeS001G016082E0AtanRatio = N3.frac (7757751418750000000) (187977936182507134081) := rfl
  have hInt2 : 0 < (187977936182507134081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45376271618 : Int)-1) * 187977936182507134081 < (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90850107100306321022 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 ≤ (45376271618 : Int) * 187977936182507134081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97127829082200813058 rfl
  have hBridge5 : (rup q11EdgeS001G016082E0AtanRatio) = N3.frac (45376271618) 1099511627776 := root129_rup_cert (45376271618 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082E0AtanUp = N3.frac (22688135809) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45376271618 : Int) * 549755813888 = (22688135809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082E0AtanRatio) = q11EdgeS001G016082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082E0AtanH0 : Rat := ((8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G016082E0AtanH1 : Rat := ((2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G016082E0AtanH2 : Rat := ((1222937412226584649773494576769257542377249091113965385337114142171385967813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G016082E0AtanH3 : Rat := ((144497261897475598365003310808337798650233732934719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G016082E0AtanH4 : Rat := ((13279652961528183083615735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G016082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082E0AtanP1 : Rat := ((2059006025859759794689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G016082E0AtanP2 : Rat := ((4239505814526801820374014907013671432606721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G016082E0AtanP3 : Rat := ((8729168018778174120811449293753518750752319571508083947041504769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G016082E0AtanP4 : Rat := ((17973409551406561356880359863563634699627558611778689222254545952849414114157054371841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G016082E0AtanP5 : Rat := ((37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G016082E0AtanP6 : Rat := ((76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G016082E0AtanH6_exact : hsum (-q11EdgeS001G016082E0AtanDown ^ 2) 6 0 = q11EdgeS001G016082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge8 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (-2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082E0AtanH5_exact : hsum (-q11EdgeS001G016082E0AtanDown ^ 2) 5 1 = q11EdgeS001G016082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge8 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (-2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2059006025859759794689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH6)) = q11EdgeS001G016082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E0AtanDown ^ 2) 5 0 q11EdgeS001G016082E0AtanH6 q11EdgeS001G016082E0AtanH5 q11EdgeS001G016082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_338a9e0c460f5314 : q11EdgeS001G016082E0AtanH4 = N3.frac (13279652961528183083615735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanH4_exact : hsum (-q11EdgeS001G016082E0AtanDown ^ 2) 4 2 = q11EdgeS001G016082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge8 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (-2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E0AtanH4 = N3.frac (13279652961528183083615735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_338a9e0c460f5314
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2059006025859759794689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2059006025859759794689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH5) = N3.frac (-2059006025859759794689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2059006025859759794689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279652961528183083615735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH5)) = N3.frac (13279652961528183083615735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279652961528183083615735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279652961528183083615735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH5)) = q11EdgeS001G016082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E0AtanDown ^ 2) 4 1 q11EdgeS001G016082E0AtanH5 q11EdgeS001G016082E0AtanH4 q11EdgeS001G016082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b969cd7e57e0b863 : q11EdgeS001G016082E0AtanH3 = N3.frac (144497261897475598365003310808337798650233732934719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanH3_exact : hsum (-q11EdgeS001G016082E0AtanDown ^ 2) 3 3 = q11EdgeS001G016082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge8 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (-2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E0AtanH3 = N3.frac (144497261897475598365003310808337798650233732934719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b969cd7e57e0b863
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E0AtanH4 = N3.frac (13279652961528183083615735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_338a9e0c460f5314
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2059006025859759794689 : Int) * (13279652961528183083615735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-27342885469112933880212518653460042243369831415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH4) = N3.frac (-27342885469112933880212518653460042243369831415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-27342885469112933880212518653460042243369831415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144497261897475598365003310808337798650233732934719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH4)) = N3.frac (144497261897475598365003310808337798650233732934719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144497261897475598365003310808337798650233732934719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144497261897475598365003310808337798650233732934719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH4)) = q11EdgeS001G016082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E0AtanDown ^ 2) 3 2 q11EdgeS001G016082E0AtanH4 q11EdgeS001G016082E0AtanH3 q11EdgeS001G016082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_77b5d7d34736eb98 : q11EdgeS001G016082E0AtanH2 = N3.frac (1222937412226584649773494576769257542377249091113965385337114142171385967813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanH2_exact : hsum (-q11EdgeS001G016082E0AtanDown ^ 2) 2 4 = q11EdgeS001G016082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge8 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (-2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E0AtanH2 = N3.frac (1222937412226584649773494576769257542377249091113965385337114142171385967813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77b5d7d34736eb98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E0AtanH3 = N3.frac (144497261897475598365003310808337798650233732934719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b969cd7e57e0b863
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2059006025859759794689 : Int) * (144497261897475598365003310808337798650233732934719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-297520732967138125546118249116997818239449884167710528231791064879907391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH3) = N3.frac (-297520732967138125546118249116997818239449884167710528231791064879907391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-297520732967138125546118249116997818239449884167710528231791064879907391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222937412226584649773494576769257542377249091113965385337114142171385967813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH3)) = N3.frac (1222937412226584649773494576769257542377249091113965385337114142171385967813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222937412226584649773494576769257542377249091113965385337114142171385967813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222937412226584649773494576769257542377249091113965385337114142171385967813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH3)) = q11EdgeS001G016082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E0AtanDown ^ 2) 2 3 q11EdgeS001G016082E0AtanH3 q11EdgeS001G016082E0AtanH2 q11EdgeS001G016082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_983a3a2cb37ac303 : q11EdgeS001G016082E0AtanH1 = N3.frac (2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanH1_exact : hsum (-q11EdgeS001G016082E0AtanDown ^ 2) 1 5 = q11EdgeS001G016082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge8 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (-2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E0AtanH1 = N3.frac (2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_983a3a2cb37ac303
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E0AtanH2 = N3.frac (1222937412226584649773494576769257542377249091113965385337114142171385967813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77b5d7d34736eb98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2059006025859759794689 : Int) * (1222937412226584649773494576769257542377249091113965385337114142171385967813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2518035501023878877509565595709664982208640515090657085611319408841680316252452229662480442345157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH2) = N3.frac (-2518035501023878877509565595709664982208640515090657085611319408841680316252452229662480442345157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2518035501023878877509565595709664982208640515090657085611319408841680316252452229662480442345157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH2)) = N3.frac (2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH2)) = q11EdgeS001G016082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E0AtanDown ^ 2) 1 4 q11EdgeS001G016082E0AtanH2 q11EdgeS001G016082E0AtanH1 q11EdgeS001G016082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab406e3a33ed93a9 : q11EdgeS001G016082E0AtanH0 = N3.frac (8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanH0_exact : hsum (-q11EdgeS001G016082E0AtanDown ^ 2) 0 6 = q11EdgeS001G016082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge8 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (-2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082E0AtanH0 = N3.frac (8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab406e3a33ed93a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082E0AtanH1 = N3.frac (2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_983a3a2cb37ac303
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2059006025859759794689 : Int) * (2464546990987627266288740505030123027383915082806843292203221737625822102960387383046858729969400123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5074517105458063656715711241322231987471817889371670206252291104931375661179126595573525857879116179837619816002971346747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH1) = N3.frac (-5074517105458063656715711241322231987471817889371670206252291104931375661179126595573525857879116179837619816002971346747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5074517105458063656715711241322231987471817889371670206252291104931375661179126595573525857879116179837619816002971346747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH1)) = N3.frac (8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082E0AtanDown ^ 2)) * q11EdgeS001G016082E0AtanH1)) = q11EdgeS001G016082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082E0AtanDown ^ 2) 0 5 q11EdgeS001G016082E0AtanH1 q11EdgeS001G016082E0AtanH0 q11EdgeS001G016082E0AtanH1_exact hBridge33
theorem q11EdgeS001G016082E0AtanP0_exact : (q11EdgeS001G016082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ebf57878bced8c0 : q11EdgeS001G016082E0AtanP1 = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanP1_exact : (q11EdgeS001G016082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G016082E0AtanP1 = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ebf57878bced8c0
  have hBridge2 : q11EdgeS001G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge10 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2059006025859759794689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E0AtanP0 * (q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2059006025859759794689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2059006025859759794689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E0AtanP0 * (q11EdgeS001G016082E0AtanDown ^ 2)) = q11EdgeS001G016082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0AtanDown ^ 2) 0 q11EdgeS001G016082E0AtanP0 q11EdgeS001G016082E0AtanP1 q11EdgeS001G016082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac1b868cd4b8b90e : q11EdgeS001G016082E0AtanP2 = N3.frac (4239505814526801820374014907013671432606721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanP2_exact : (q11EdgeS001G016082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G016082E0AtanP2 = N3.frac (4239505814526801820374014907013671432606721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac1b868cd4b8b90e
  have hBridge2 : q11EdgeS001G016082E0AtanP1 = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ebf57878bced8c0
  have hBridge3 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge10 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2059006025859759794689 : Int) * (2059006025859759794689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4239505814526801820374014907013671432606721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E0AtanP1 * (q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (4239505814526801820374014907013671432606721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4239505814526801820374014907013671432606721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4239505814526801820374014907013671432606721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E0AtanP1 * (q11EdgeS001G016082E0AtanDown ^ 2)) = q11EdgeS001G016082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0AtanDown ^ 2) 1 q11EdgeS001G016082E0AtanP1 q11EdgeS001G016082E0AtanP2 q11EdgeS001G016082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a294ab8c3ef9a0b : q11EdgeS001G016082E0AtanP3 = N3.frac (8729168018778174120811449293753518750752319571508083947041504769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanP3_exact : (q11EdgeS001G016082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G016082E0AtanP3 = N3.frac (8729168018778174120811449293753518750752319571508083947041504769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a294ab8c3ef9a0b
  have hBridge2 : q11EdgeS001G016082E0AtanP2 = N3.frac (4239505814526801820374014907013671432606721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac1b868cd4b8b90e
  have hBridge3 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge10 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4239505814526801820374014907013671432606721 : Int) * (2059006025859759794689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8729168018778174120811449293753518750752319571508083947041504769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E0AtanP2 * (q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (8729168018778174120811449293753518750752319571508083947041504769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8729168018778174120811449293753518750752319571508083947041504769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8729168018778174120811449293753518750752319571508083947041504769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E0AtanP2 * (q11EdgeS001G016082E0AtanDown ^ 2)) = q11EdgeS001G016082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0AtanDown ^ 2) 2 q11EdgeS001G016082E0AtanP2 q11EdgeS001G016082E0AtanP3 q11EdgeS001G016082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27f8f75d18fc62f4 : q11EdgeS001G016082E0AtanP4 = N3.frac (17973409551406561356880359863563634699627558611778689222254545952849414114157054371841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanP4_exact : (q11EdgeS001G016082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G016082E0AtanP4 = N3.frac (17973409551406561356880359863563634699627558611778689222254545952849414114157054371841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27f8f75d18fc62f4
  have hBridge2 : q11EdgeS001G016082E0AtanP3 = N3.frac (8729168018778174120811449293753518750752319571508083947041504769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a294ab8c3ef9a0b
  have hBridge3 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge10 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8729168018778174120811449293753518750752319571508083947041504769 : Int) * (2059006025859759794689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17973409551406561356880359863563634699627558611778689222254545952849414114157054371841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E0AtanP3 * (q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (17973409551406561356880359863563634699627558611778689222254545952849414114157054371841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17973409551406561356880359863563634699627558611778689222254545952849414114157054371841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17973409551406561356880359863563634699627558611778689222254545952849414114157054371841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E0AtanP3 * (q11EdgeS001G016082E0AtanDown ^ 2)) = q11EdgeS001G016082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0AtanDown ^ 2) 3 q11EdgeS001G016082E0AtanP3 q11EdgeS001G016082E0AtanP4 q11EdgeS001G016082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8e0d4e9922900717 : q11EdgeS001G016082E0AtanP5 = N3.frac (37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanP5_exact : (q11EdgeS001G016082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G016082E0AtanP5 = N3.frac (37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e0d4e9922900717
  have hBridge2 : q11EdgeS001G016082E0AtanP4 = N3.frac (17973409551406561356880359863563634699627558611778689222254545952849414114157054371841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27f8f75d18fc62f4
  have hBridge3 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge10 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17973409551406561356880359863563634699627558611778689222254545952849414114157054371841 : Int) * (2059006025859759794689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E0AtanP4 * (q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E0AtanP4 * (q11EdgeS001G016082E0AtanDown ^ 2)) = q11EdgeS001G016082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0AtanDown ^ 2) 4 q11EdgeS001G016082E0AtanP4 q11EdgeS001G016082E0AtanP5 q11EdgeS001G016082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2d08edc8c8a96e35 : q11EdgeS001G016082E0AtanP6 = N3.frac (76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanP6_exact : (q11EdgeS001G016082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G016082E0AtanP6 = N3.frac (76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d08edc8c8a96e35
  have hBridge2 : q11EdgeS001G016082E0AtanP5 = N3.frac (37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e0d4e9922900717
  have hBridge3 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45376271617 : Int) * (45376271617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2059006025859759794689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082E0AtanDown ^ 2) = (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanDown) := pow_two q11EdgeS001G016082E0AtanDown
  have hBridge10 : (q11EdgeS001G016082E0AtanDown ^ 2) = N3.frac (2059006025859759794689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37007358571591471964127452946604641271266115058931343052053833903387415096888140901194817217060028022952449 : Int) * (2059006025859759794689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082E0AtanP5 * (q11EdgeS001G016082E0AtanDown ^ 2)) = N3.frac (76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082E0AtanP5 * (q11EdgeS001G016082E0AtanDown ^ 2)) = q11EdgeS001G016082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082E0AtanDown ^ 2) 5 q11EdgeS001G016082E0AtanP5 q11EdgeS001G016082E0AtanP6 q11EdgeS001G016082E0AtanP5_exact hBridge19
def q11EdgeS001G016082E0AtanSeries : QI := ⟨((6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Rat) / (45045 * 2 ^ 520)), ((6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G016082E0AtanShifted : QI := ⟨((6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Rat) / (45045 * 2 ^ 520)), ((6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G016082E0AtanPositive : QI := ⟨((4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G016082E0AtanValue : QI := ⟨((1681758289433 : Rat) / 1099511627776), ((1681758289435 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3d28001fe14ec4ad : q11EdgeS001G016082E0AtanSeries.lo = N3.frac (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a55efa9de7c43997 : q11EdgeS001G016082E0AtanSeries.hi = N3.frac (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanSeries_exact : atser q11EdgeS001G016082E0AtanRatio = q11EdgeS001G016082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082E0AtanRatio q11EdgeS001G016082E0AtanDown q11EdgeS001G016082E0AtanUp q11EdgeS001G016082E0AtanH0 q11EdgeS001G016082E0AtanP6 q11EdgeS001G016082E0AtanSeries
    q11EdgeS001G016082E0AtanDown_exact q11EdgeS001G016082E0AtanUp_exact q11EdgeS001G016082E0AtanH0_exact q11EdgeS001G016082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E0AtanDown = N3.frac (45376271617) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082E0AtanUp = N3.frac (22688135809) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082E0AtanH0 = N3.frac (8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab406e3a33ed93a9
  have hBridge7 : q11EdgeS001G016082E0AtanP6 = N3.frac (76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d08edc8c8a96e35
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (45376271617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45376271617 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45376271617 : Int) * (8942421310465680199501044219749113912564958754263887801751982379308412634627175612796147623257798469745566871069567093201093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (405773738297339789489218130390463628491621157589880129786711000911696452321957300135796415404174849776621799223289495723697949969277381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanH0) = N3.frac (405773738297339789489218130390463628491621157589880129786711000911696452321957300135796415404174849776621799223289495723697949969277381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45376271617 : Int) * (76198374300059673620250697728824478188901904743721116443670195269604786470220312331936025412710489971258342820707409131849743361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3457598129013340009500865371776904532417905064619750155046463860921015335116003574204503752594565717120973087109721328851160120380478484737 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanP6) = N3.frac (3457598129013340009500865371776904532417905064619750155046463860921015335116003574204503752594565717120973087109721328851160120380478484737) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3457598129013340009500865371776904532417905064619750155046463860921015335116003574204503752594565717120973087109721328851160120380478484737 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3457598129013340009500865371776904532417905064619750155046463860921015335116003574204503752594565717120973087109721328851160120380478484737 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanP6) / (13 : Rat)) = N3.frac (3457598129013340009500865371776904532417905064619750155046463860921015335116003574204503752594565717120973087109721328851160120380478484737) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((405773738297339789489218130390463628491621157589880129786711000911696452321957300135796415404174849776621799223289495723697949969277381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3457598129013340009500865371776904532417905064619750155046463860921015335116003574204503752594565717120973087109721328851160120380478484737 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanH0) - ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanP6) / (13 : Rat))) = N3.frac (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((405773738297339789489218130390463628491621157589880129786711000911696452321957300135796415404174849776621799223289495723697949969277381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3457598129013340009500865371776904532417905064619750155046463860921015335116003574204503752594565717120973087109721328851160120380478484737 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6377154538939646141397344932556848726562471245453967208226159573778837430762599775556883509092171277494289122255755193095642011315073199010819596637788281079433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanH0) + ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanP6) / (13 : Rat))) = N3.frac (6377154538939646141397344932556848726562471245453967208226159573778837430762599775556883509092171277494289122255755193095642011315073199010819596637788281079433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22688135809 : Int) * 1099511627776 - (45376271617 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G016082E0AtanUp - q11EdgeS001G016082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6377154538939646141397344932556848726562471245453967208226159573778837430762599775556883509092171277494289122255755193095642011315073199010819596637788281079433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanH0) + ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G016082E0AtanUp - q11EdgeS001G016082E0AtanDown)) = N3.frac (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082E0AtanSeries.lo = N3.frac (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d28001fe14ec4ad
  have hBridge52 : q11EdgeS001G016082E0AtanSeries.hi = N3.frac (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a55efa9de7c43997
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanH0) - ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanP6) / (13 : Rat))) = q11EdgeS001G016082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanH0) + ((q11EdgeS001G016082E0AtanDown * q11EdgeS001G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G016082E0AtanUp - q11EdgeS001G016082E0AtanDown)) = q11EdgeS001G016082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_52e83dcd2cc067f0 : q11EdgeS001G016082E0AtanShifted.lo = N3.frac (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ba4aa8d828fec3b : q11EdgeS001G016082E0AtanShifted.hi = N3.frac (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanShifted_exact : atanS q11EdgeS001G016082E0AtanReduced = q11EdgeS001G016082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082E0AtanReduced q11EdgeS001G016082E0AtanRatio q11EdgeS001G016082E0AtanIndex q11EdgeS001G016082E0AtanSeries q11EdgeS001G016082E0AtanShifted
    q11EdgeS001G016082E0AtanIndex_exact q11EdgeS001G016082E0AtanRatio_exact q11EdgeS001G016082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E0AtanSeries.lo = N3.frac (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d28001fe14ec4ad
  have hBridge5 : q11EdgeS001G016082E0AtanSeries.hi = N3.frac (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a55efa9de7c43997
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082E0AtanSeries.lo) = N3.frac (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082E0AtanSeries.hi) = N3.frac (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082E0AtanShifted.lo = N3.frac (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52e83dcd2cc067f0
  have hBridge17 : q11EdgeS001G016082E0AtanShifted.hi = N3.frac (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ba4aa8d828fec3b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082E0AtanSeries.lo) = q11EdgeS001G016082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082E0AtanSeries.hi) = q11EdgeS001G016082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a8e457c81fe0affc : q11EdgeS001G016082E0AtanPositive.lo = N3.frac (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4660c02b57135627 : q11EdgeS001G016082E0AtanPositive.hi = N3.frac (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082E0AtanPositive_exact : atanP q11EdgeS001G016082E0AtanMagnitude = q11EdgeS001G016082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082E0AtanMagnitude q11EdgeS001G016082E0AtanReduced q11EdgeS001G016082E0AtanShifted q11EdgeS001G016082E0AtanPositive
    q11EdgeS001G016082E0AtanReduced_exact q11EdgeS001G016082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E0AtanMagnitude = N3.frac (187977936182507134081) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (187977936182507134081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180220184763757134080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082E0AtanShifted.lo = N3.frac (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52e83dcd2cc067f0
  have hBridge24 : q11EdgeS001G016082E0AtanShifted.hi = N3.frac (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ba4aa8d828fec3b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6377154539080265304846328802619432773778504421696412811562503199269288156008924645532019851450490465906784118096649597208005772643398653075293137449410122057353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082E0AtanShifted.hi) = N3.frac (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6377154538939646117436189898494402460721474219040018798570077475963968856290605219374247236738266508257078116775414773447298517644704390072279962401072381852023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082E0AtanShifted.lo) = N3.frac (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082E0AtanPositive.lo = N3.frac (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8e457c81fe0affc
  have hBridge46 : q11EdgeS001G016082E0AtanPositive.hi = N3.frac (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4660c02b57135627
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082E0AtanShifted.hi) = q11EdgeS001G016082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082E0AtanShifted.lo) = q11EdgeS001G016082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082E0AtanValue_exact : atanI q11EdgeS001G016082E0AtanArgument = q11EdgeS001G016082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082E0AtanArgument q11EdgeS001G016082E0AtanMagnitude q11EdgeS001G016082E0AtanPositive q11EdgeS001G016082E0AtanValue
    q11EdgeS001G016082E0AtanMagnitude_exact q11EdgeS001G016082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E0AtanArgument = N3.frac (187977936182507134081) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (187977936182507134081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187977936182507134081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082E0AtanPositive.lo = N3.frac (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8e457c81fe0affc
  have hBridge10 : q11EdgeS001G016082E0AtanPositive.hi = N3.frac (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4660c02b57135627
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681758289433 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1659373724680130445996457159415198296834720065092884240065741360220941893680372679120756560638871613480705473957232542977411726575403870432540855113360226240112748749737951232 rfl
  have hInt13 : (4510640025778611659690609487852219538687779712702148922196862968644359090703103114229682847036420446945536656892368287392330156815636477730955110752355028431790074003802249307 : Int) * 1099511627776 < ((1681758289433 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1289623873973503764698425438456785779397252754187312828779755833296865043500598627373581465537535441696528339773286324994792099846784280169202815391908612159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G016082E0AtanPositive.lo) = N3.frac (1681758289433) 1099511627776 := root129_rdn_cert (1681758289433 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681758289435 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1659374243394258215953592757521040822512571643786443611545000746173747950019670823223891196274121975575755284246316080914380508272159888178092328438284674745878453218101428223 rfl
  have hInt17 : (4510640025781293757853893807360323645582948579935290771841946968393403647895595664935693753188241440365553093447376658265458819609087165160930974684429686458612612241582499749 : Int) * 1099511627776 ≤ (1681758289435 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1289623355259375994741289840350943253719401175493753457300496447344058987161300483270446829902285079601478529484202787057823318150028262423651342066984163654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G016082E0AtanPositive.hi) = N3.frac (1681758289435) 1099511627776 := root129_rup_cert (1681758289435 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082E0AtanValue.lo = N3.frac (1681758289433) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082E0AtanValue.hi = N3.frac (1681758289435) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681758289433 : Int) * 1099511627776 = (1681758289433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082E0AtanPositive.lo) = q11EdgeS001G016082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681758289435 : Int) * 1099511627776 = (1681758289435 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082E0AtanPositive.hi) = q11EdgeS001G016082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082E0 : EV := ⟨⟨((-158143350819 : Rat) / 1099511627776), ((-9883959409 : Rat) / 68719476736)⟩, ⟨((964257229197 : Rat) / 1099511627776), ((964257229311 : Rat) / 1099511627776)⟩, ⟨((1681758289433 : Rat) / 1099511627776), ((1681758289435 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082E0AtU_exact : edge q11EdgeS001G016082E0U q11EdgeS001G016082Y = q11EdgeS001G016082E0 := by
  refine q11Edge082_exact q11EdgeS001G016082E0U q11EdgeS001G016082Y q11EdgeS001G016082E0LogArgument q11EdgeS001G016082E0AtanArgument q11EdgeS001G016082E0LogValue q11EdgeS001G016082E0AtanValue q11EdgeS001G016082E0
    q11EdgeS001G016082E0LogArgument_exact q11EdgeS001G016082E0AtanArgument_exact q11EdgeS001G016082E0LogValue_exact q11EdgeS001G016082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082E0U = N3.frac (187977936182507134081) (78271896254945845000) := rfl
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
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (187977936182507134081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187977936182507134081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082E0LogValue.lo = N3.frac (964257229197) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G016082E0LogValue.hi = N3.frac (964257229311) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (964257229197 : Int) * (1099511627776 : Int) = (964257229197 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.lo) = N3.frac (964257229197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (964257229311 : Int) * (1099511627776 : Int) = (964257229311 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.hi) = N3.frac (964257229311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082E0AtanValue.lo = N3.frac (1681758289433) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082E0AtanValue.hi = N3.frac (1681758289435) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((964257229197 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135254398579 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.lo) - (1 : Rat)) = N3.frac (-135254398579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187977936182507134081 : Int) * (-135254398579 : Int) * (86060860060389704326677790720000 : Int) = (-25424842704486645600502568870899 : Int) * 78271896254945845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.lo) - (1 : Rat))) = N3.frac (-25424842704486645600502568870899) (86060860060389704326677790720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1681758289433 : Int) * (1075760750754871304083472384 : Int) = (163083284448042861038359375 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082E0AtanValue.lo) = N3.frac (163083284448042861038359375) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86060860060389704326677790720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25424842704486645600502568870899 : Int) * 1075760750754871304083472384 + (163083284448042861038359375 : Int) * 86060860060389704326677790720000) * (86060860060389704326677790720000 : Int) = (-12378179948643216717433818870899 : Int) * 86060860060389704326677790720000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E0AtanValue.lo)) = N3.frac (-12378179948643216717433818870899) (86060860060389704326677790720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((964257229311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135254398465 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.hi) - (1 : Rat)) = N3.frac (-135254398465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17212172012077940865335558144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187977936182507134081 : Int) * (-135254398465 : Int) * (17212172012077940865335558144000 : Int) = (-5084968536611432175139351117133 : Int) * 78271896254945845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.hi) - (1 : Rat))) = N3.frac (-5084968536611432175139351117133) (17212172012077940865335558144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1681758289435 : Int) * (1075760750754871304083472384 : Int) = (163083284448236804823828125 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082E0AtanValue.hi) = N3.frac (163083284448236804823828125) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17212172012077940865335558144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17212172012077940865335558144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5084968536611432175139351117133 : Int) * 1075760750754871304083472384 + (163083284448236804823828125 : Int) * 17212172012077940865335558144000) * (17212172012077940865335558144000 : Int) = (-2475635985439643297958101117133 : Int) * 17212172012077940865335558144000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E0AtanValue.hi)) = N3.frac (-2475635985439643297958101117133) (17212172012077940865335558144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86060860060389704326677790720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-158143350819 : Int) * 86060860060389704326677790720000 ≤ (-12378179948643216717433818870899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78127241543094414314716713189376 rfl
  have hInt80 : (-12378179948643216717433818870899 : Int) * 1099511627776 < ((-158143350819 : Int)+1) * 86060860060389704326677790720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7933618517295290011961077530623 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E0AtanValue.lo))) = N3.frac (-158143350819) 1099511627776 := root129_rdn_cert (-158143350819 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17212172012077940865335558144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-158143350544 : Int)-1) * 17212172012077940865335558144000 < (-2475635985439643297958101117133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15295738589821074274912716193791 rfl
  have hInt84 : (-2475635985439643297958101117133 : Int) * 1099511627776 ≤ (-158143350544 : Int) * 17212172012077940865335558144000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1916433422256866590422841950208 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E0AtanValue.hi))) = N3.frac (-158143350544) 1099511627776 := root129_rup_cert (-158143350544 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082E0.g.lo = N3.frac (-158143350819) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-158143350819 : Int) * 1099511627776 = (-158143350819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E0AtanValue.lo))) = q11EdgeS001G016082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082E0.g.hi = N3.frac (-9883959409) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-158143350544 : Int) * 68719476736 = (-9883959409 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082E0AtanValue.hi))) = q11EdgeS001G016082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082E0.l.lo = N3.frac (964257229197) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (964257229197 : Int) * 1099511627776 = (964257229197 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.lo) = q11EdgeS001G016082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082E0.l.hi = N3.frac (964257229311) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (964257229311 : Int) * 1099511627776 = (964257229311 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082E0LogValue.hi) = q11EdgeS001G016082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082E0.a.lo = N3.frac (1681758289433) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681758289433 : Int) * 1099511627776 = (1681758289433 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082E0AtanValue.lo = q11EdgeS001G016082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082E0.a.hi = N3.frac (1681758289435) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681758289435 : Int) * 1099511627776 = (1681758289435 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082E0AtanValue.hi = q11EdgeS001G016082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082E0_exact : edge (q11EdgeS001G016082X) q11EdgeS001G016082Y = q11EdgeS001G016082E0 := by
  rw [q11EdgeS001G016082E0U_exact]
  exact q11EdgeS001G016082E0AtU_exact

end Li2Lean.P0.Q11Data
end
