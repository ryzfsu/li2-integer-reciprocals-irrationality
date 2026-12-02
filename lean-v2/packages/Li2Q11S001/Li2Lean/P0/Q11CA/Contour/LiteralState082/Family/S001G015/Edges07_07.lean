/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082P07U : Rat := ((799429064249770136227 : Rat) / 626133889390079880625)
def q11EdgeS001G015082P07LogArgument : Rat := ((642803222111336797241567886506854137795529 : Rat) / 392043647442748786504936314518414250390625)
def q11EdgeS001G015082P07AtanArgument : Rat := ((799429064249770136227 : Rat) / 60962228831250000000)
theorem q11EdgeS001G015082P07U_exact : q11EdgeS001G015082X - pinnedEdge 7 = q11EdgeS001G015082P07U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626133889390079880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (36 : Int) * 5009071115120639045000) * (626133889390079880625 : Int) = (799429064249770136227 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 7) = N3.frac (799429064249770136227) (626133889390079880625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P07U = N3.frac (799429064249770136227) (626133889390079880625) := rfl
  have hInt9 : (626133889390079880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626133889390079880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799429064249770136227 : Int) * 626133889390079880625 = (799429064249770136227 : Int) * 626133889390079880625 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 7) = q11EdgeS001G015082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P07LogArgument_exact : q11EdgeS001G015082P07U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P07LogArgument := by
  have hBridge1 : q11EdgeS001G015082P07U = N3.frac (799429064249770136227) (626133889390079880625) := rfl
  have hInt2 : (626133889390079880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626133889390079880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799429064249770136227 : Int) * (799429064249770136227 : Int) * (392043647442748786504936314518414250390625 : Int) = (639086828767263108500591324006854137795529 : Int) * 626133889390079880625 * 626133889390079880625 := rfl
  have hBridge6 : (q11EdgeS001G015082P07U * q11EdgeS001G015082P07U) = N3.frac (639086828767263108500591324006854137795529) (392043647442748786504936314518414250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07U ^ 2) = (q11EdgeS001G015082P07U * q11EdgeS001G015082P07U) := pow_two q11EdgeS001G015082P07U
  have hBridge8 : (q11EdgeS001G015082P07U ^ 2) = N3.frac (639086828767263108500591324006854137795529) (392043647442748786504936314518414250390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((639086828767263108500591324006854137795529 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 392043647442748786504936314518414250390625) * (392043647442748786504936314518414250390625 : Int) = (642803222111336797241567886506854137795529 : Int) * 392043647442748786504936314518414250390625 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P07U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (642803222111336797241567886506854137795529) (392043647442748786504936314518414250390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P07LogArgument = N3.frac (642803222111336797241567886506854137795529) (392043647442748786504936314518414250390625) := rfl
  have hInt23 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642803222111336797241567886506854137795529 : Int) * 392043647442748786504936314518414250390625 = (642803222111336797241567886506854137795529 : Int) * 392043647442748786504936314518414250390625 := rfl
  have hBridge26 : ((q11EdgeS001G015082P07U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P07AtanArgument_exact : q11EdgeS001G015082P07U / q11EdgeS001G015082Y = q11EdgeS001G015082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P07U = N3.frac (799429064249770136227) (626133889390079880625) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (626133889390079880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60962228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799429064249770136227 : Int) * 1001814223024127809 * (60962228831250000000 : Int) = (799429064249770136227 : Int) * 626133889390079880625 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P07U / q11EdgeS001G015082Y) = N3.frac (799429064249770136227) (60962228831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P07AtanArgument = N3.frac (799429064249770136227) (60962228831250000000) := rfl
  have hInt10 : (60962228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60962228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799429064249770136227 : Int) * 60962228831250000000 = (799429064249770136227 : Int) * 60962228831250000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P07U / q11EdgeS001G015082Y) = q11EdgeS001G015082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P07LogK : Int := 1
def q11EdgeS001G015082P07LogDown : Rat := ((450695746311 : Rat) / 549755813888)
def q11EdgeS001G015082P07LogUp : Rat := ((901391492623 : Rat) / 1099511627776)
def q11EdgeS001G015082P07LogY : Rat := ((-99060067577 : Rat) / 1000451560199)
theorem q11EdgeS001G015082P07LogK_exact : logRed q11EdgeS001G015082P07LogArgument = q11EdgeS001G015082P07LogK := by
  have hBridge1 : q11EdgeS001G015082P07LogArgument = N3.frac (642803222111336797241567886506854137795529) (392043647442748786504936314518414250390625) := rfl
  have hInt2 : (392043647442748786504936314518414250390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (185082044024006713289675781714767743470944 : Int) * 642803222111336797241567886506854137795529 + (-303464512254231881770337799071506096213183 : Int) * 392043647442748786504936314518414250390625 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P07LogArgument.num = (642803222111336797241567886506854137795529 : Int) ∧ q11EdgeS001G015082P07LogArgument.den = (392043647442748786504936314518414250390625 : Nat) := N3.canonical hInt2 (185082044024006713289675781714767743470944) (-303464512254231881770337799071506096213183) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642803222111336797241567886506854137795529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642803222111336797241567886506854137795529 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642803222111336797241567886506854137795529 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392043647442748786504936314518414250390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392043647442748786504936314518414250390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392043647442748786504936314518414250390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642803222111336797241567886506854137795529 : Int) * 1 * (392043647442748786504936314518414250390625 : Int) = (642803222111336797241567886506854137795529 : Int) * 392043647442748786504936314518414250390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P07LogArgument / pow2z (0 : Int)) = N3.frac (642803222111336797241567886506854137795529) (392043647442748786504936314518414250390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (392043647442748786504936314518414250390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392043647442748786504936314518414250390624 rfl
  have hInt41 : (4 : Int) * 392043647442748786504936314518414250390625 < (642803222111336797241567886506854137795529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360235076563015245704958401446905411824086 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G015082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642803222111336797241567886506854137795529 : Int) - (Nat.log2 392043647442748786504936314518414250390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G015082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G015082P07LogDown_exact : rdn (q11EdgeS001G015082P07LogArgument / pow2z q11EdgeS001G015082P07LogK) = q11EdgeS001G015082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogArgument = N3.frac (642803222111336797241567886506854137795529) (392043647442748786504936314518414250390625) := rfl
  have hInt10 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784087294885497573009872629036828500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642803222111336797241567886506854137795529 : Int) * 1 * (784087294885497573009872629036828500781250 : Int) = (642803222111336797241567886506854137795529 : Int) * 392043647442748786504936314518414250390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P07LogArgument / pow2z q11EdgeS001G015082P07LogK) = N3.frac (642803222111336797241567886506854137795529) (784087294885497573009872629036828500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784087294885497573009872629036828500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901391492622 : Int) * 784087294885497573009872629036828500781250 ≤ (642803222111336797241567886506854137795529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508673521915263353949079100321664434076004 rfl
  have hInt18 : (642803222111336797241567886506854137795529 : Int) * 1099511627776 < ((901391492622 : Int)+1) * 784087294885497573009872629036828500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275413772970234219060793528715164066705245 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P07LogArgument / pow2z q11EdgeS001G015082P07LogK)) = N3.frac (901391492622) 1099511627776 := root129_rdn_cert (901391492622 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P07LogDown = N3.frac (450695746311) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901391492622 : Int) * 549755813888 = (450695746311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P07LogArgument / pow2z q11EdgeS001G015082P07LogK)) = q11EdgeS001G015082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P07LogUp_exact : rup (q11EdgeS001G015082P07LogArgument / pow2z q11EdgeS001G015082P07LogK) = q11EdgeS001G015082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogArgument = N3.frac (642803222111336797241567886506854137795529) (392043647442748786504936314518414250390625) := rfl
  have hInt10 : (392043647442748786504936314518414250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784087294885497573009872629036828500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642803222111336797241567886506854137795529 : Int) * 1 * (784087294885497573009872629036828500781250 : Int) = (642803222111336797241567886506854137795529 : Int) * 392043647442748786504936314518414250390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P07LogArgument / pow2z q11EdgeS001G015082P07LogK) = N3.frac (642803222111336797241567886506854137795529) (784087294885497573009872629036828500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784087294885497573009872629036828500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901391492623 : Int)-1) * 784087294885497573009872629036828500781250 < (642803222111336797241567886506854137795529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508673521915263353949079100321664434076003 rfl
  have hInt18 : (642803222111336797241567886506854137795529 : Int) * 1099511627776 ≤ (901391492623 : Int) * 784087294885497573009872629036828500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275413772970234219060793528715164066705246 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P07LogArgument / pow2z q11EdgeS001G015082P07LogK)) = N3.frac (901391492623) 1099511627776 := root129_rup_cert (901391492623 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P07LogUp = N3.frac (901391492623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901391492623 : Int) * 1099511627776 = (901391492623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P07LogArgument / pow2z q11EdgeS001G015082P07LogK)) = q11EdgeS001G015082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P07LogY_exact : logCoordinate q11EdgeS001G015082P07LogDown = q11EdgeS001G015082P07LogY := by
  have hBridge1 : q11EdgeS001G015082P07LogDown = N3.frac (450695746311) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450695746311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99060067577 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P07LogDown - (1 : Rat)) = N3.frac (-99060067577) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450695746311 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000451560199 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P07LogDown + (1 : Rat)) = N3.frac (1000451560199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99060067577 : Int) * 549755813888 * (1000451560199 : Int) = (-99060067577 : Int) * 549755813888 * (1000451560199 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P07LogDown - (1 : Rat)) / (q11EdgeS001G015082P07LogDown + (1 : Rat))) = N3.frac (-99060067577) (1000451560199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P07LogDown = ((q11EdgeS001G015082P07LogDown - (1 : Rat)) / (q11EdgeS001G015082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P07LogDown = N3.frac (-99060067577) (1000451560199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt23 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99060067577 : Int) * 1000451560199 = (-99060067577 : Int) * 1000451560199 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P07LogDown = q11EdgeS001G015082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P07LogH0 : Rat := ((498874383117712684423198347322730457783596976724903170590174956840530781408879137734419494668546930263655948492655619000564 : Rat) / 497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495)
def q11EdgeS001G015082P07LogH1 : Rat := ((166577988247976907576131751836879532772763159366781619754614187433692452556903886576011726090694661 : Rat) / 496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495)
def q11EdgeS001G015082P07LogH2 : Rat := ((99969039381882936230816362197583073491009192901157946356514517425204817824 : Rat) / 496342648709496177350162379540600536982834015319197586722938199393163206495)
def q11EdgeS001G015082P07LogH3 : Rat := ((14277325866452178775541337246149283057667298751545 : Rat) / 99178938995798568750921399028322466993414293920899)
def q11EdgeS001G015082P07LogH4 : Rat := ((11098252640245984789973972 : Rat) / 99089429106156718771040499)
def q11EdgeS001G015082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P07LogP1 : Rat := ((9812896988359806650929 : Rat) / 1000903324304613320919601)
def q11EdgeS001G015082P07LogP2 : Rat := ((96292947304160963346456563829756743256563041 : Rat) / 1001807464604025946979004030589115828216305999201)
def q11EdgeS001G015082P07LogP3 : Rat := ((944912772601290679967214851005876551225970868164918560781369715089 : Rat) / 1002712421635345812828610867758788963601684879432722397420077170491238801)
def q11EdgeS001G015082P07LogP4 : Rat := ((9272331700521920138492460701166259506885373408385903719517735735114041614495520007167681 : Rat) / 1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401)
def q11EdgeS001G015082P07LogP5 : Rat := ((90988435819124714770456801961566128146144624897991861772880511628613265461258392597022644449498145375537425649 : Rat) / 1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001)
def q11EdgeS001G015082P07LogP6 : Rat := ((892860147825058470732722189782495191553383519817924088587432912686315724588010289899202816124503833263346391594714935338265034277921 : Rat) / 1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601)
theorem q11EdgeS001G015082P07LogH6_exact : hsum (q11EdgeS001G015082P07LogY ^ 2) 6 0 = q11EdgeS001G015082P07LogH6 := by
  have hBridge1 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt2 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge6 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge8 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P07LogH5_exact : hsum (q11EdgeS001G015082P07LogY ^ 2) 5 1 = q11EdgeS001G015082P07LogH5 := by
  have hBridge1 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt2 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge6 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge8 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9812896988359806650929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1000903324304613320919601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH6)) = q11EdgeS001G015082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 5 0 q11EdgeS001G015082P07LogH6 q11EdgeS001G015082P07LogH5 q11EdgeS001G015082P07LogH6_exact hBridge32
theorem q11EdgeS001G015082P07LogH4_exact : hsum (q11EdgeS001G015082P07LogY ^ 2) 4 2 = q11EdgeS001G015082P07LogH4 := by
  have hBridge1 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt2 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge6 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge8 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogH4 = N3.frac (11098252640245984789973972) (99089429106156718771040499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11009936567350746530115611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9812896988359806650929 : Int) * (1 : Int) * (11009936567350746530115611 : Int) = (9812896988359806650929 : Int) * 1000903324304613320919601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH5) = N3.frac (9812896988359806650929) (11009936567350746530115611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11009936567350746530115611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99089429106156718771040499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11009936567350746530115611 + (9812896988359806650929 : Int) * 9) * (99089429106156718771040499 : Int) = (11098252640245984789973972 : Int) * 9 * 11009936567350746530115611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH5)) = N3.frac (11098252640245984789973972) (99089429106156718771040499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99089429106156718771040499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99089429106156718771040499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11098252640245984789973972 : Int) * 99089429106156718771040499 = (11098252640245984789973972 : Int) * 99089429106156718771040499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH5)) = q11EdgeS001G015082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 4 1 q11EdgeS001G015082P07LogH5 q11EdgeS001G015082P07LogH4 q11EdgeS001G015082P07LogH5_exact hBridge32
theorem q11EdgeS001G015082P07LogH3_exact : hsum (q11EdgeS001G015082P07LogY ^ 2) 3 3 = q11EdgeS001G015082P07LogH3 := by
  have hBridge1 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt2 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge6 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge8 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogH3 = N3.frac (14277325866452178775541337246149283057667298751545) (99178938995798568750921399028322466993414293920899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P07LogH4 = N3.frac (11098252640245984789973972) (99089429106156718771040499) := rfl
  have hInt19 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99089429106156718771040499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99178938995798568750921399028322466993414293920899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9812896988359806650929 : Int) * (11098252640245984789973972 : Int) * (99178938995798568750921399028322466993414293920899 : Int) = (108906009909526096838280242103216344322399619988 : Int) * 1000903324304613320919601 * 99089429106156718771040499 := rfl
  have hBridge23 : ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH4) = N3.frac (108906009909526096838280242103216344322399619988) (99178938995798568750921399028322466993414293920899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99178938995798568750921399028322466993414293920899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99178938995798568750921399028322466993414293920899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99178938995798568750921399028322466993414293920899 + (108906009909526096838280242103216344322399619988 : Int) * 7) * (99178938995798568750921399028322466993414293920899 : Int) = (14277325866452178775541337246149283057667298751545 : Int) * 7 * 99178938995798568750921399028322466993414293920899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH4)) = N3.frac (14277325866452178775541337246149283057667298751545) (99178938995798568750921399028322466993414293920899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99178938995798568750921399028322466993414293920899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99178938995798568750921399028322466993414293920899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14277325866452178775541337246149283057667298751545 : Int) * 99178938995798568750921399028322466993414293920899 = (14277325866452178775541337246149283057667298751545 : Int) * 99178938995798568750921399028322466993414293920899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH4)) = q11EdgeS001G015082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 3 2 q11EdgeS001G015082P07LogH4 q11EdgeS001G015082P07LogH3 q11EdgeS001G015082P07LogH4_exact hBridge32
theorem q11EdgeS001G015082P07LogH2_exact : hsum (q11EdgeS001G015082P07LogY ^ 2) 2 4 = q11EdgeS001G015082P07LogH2 := by
  have hBridge1 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt2 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge6 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge8 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogH2 = N3.frac (99969039381882936230816362197583073491009192901157946356514517425204817824) (496342648709496177350162379540600536982834015319197586722938199393163206495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P07LogH3 = N3.frac (14277325866452178775541337246149283057667298751545) (99178938995798568750921399028322466993414293920899) := rfl
  have hInt19 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99178938995798568750921399028322466993414293920899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99268529741899235470032475908120107396566803063839517344587639878632641299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9812896988359806650929 : Int) * (14277325866452178775541337246149283057667298751545 : Int) * (99268529741899235470032475908120107396566803063839517344587639878632641299 : Int) = (140101927996740152156777257892593218888477967463685802385375509314435305 : Int) * 1000903324304613320919601 * 99178938995798568750921399028322466993414293920899 := rfl
  have hBridge23 : ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH3) = N3.frac (140101927996740152156777257892593218888477967463685802385375509314435305) (99268529741899235470032475908120107396566803063839517344587639878632641299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99268529741899235470032475908120107396566803063839517344587639878632641299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (496342648709496177350162379540600536982834015319197586722938199393163206495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99268529741899235470032475908120107396566803063839517344587639878632641299 + (140101927996740152156777257892593218888477967463685802385375509314435305 : Int) * 5) * (496342648709496177350162379540600536982834015319197586722938199393163206495 : Int) = (99969039381882936230816362197583073491009192901157946356514517425204817824 : Int) * 5 * 99268529741899235470032475908120107396566803063839517344587639878632641299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH3)) = N3.frac (99969039381882936230816362197583073491009192901157946356514517425204817824) (496342648709496177350162379540600536982834015319197586722938199393163206495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (496342648709496177350162379540600536982834015319197586722938199393163206495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496342648709496177350162379540600536982834015319197586722938199393163206495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99969039381882936230816362197583073491009192901157946356514517425204817824 : Int) * 496342648709496177350162379540600536982834015319197586722938199393163206495 = (99969039381882936230816362197583073491009192901157946356514517425204817824 : Int) * 496342648709496177350162379540600536982834015319197586722938199393163206495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH3)) = q11EdgeS001G015082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 2 3 q11EdgeS001G015082P07LogH3 q11EdgeS001G015082P07LogH2 q11EdgeS001G015082P07LogH3_exact hBridge32
theorem q11EdgeS001G015082P07LogH1_exact : hsum (q11EdgeS001G015082P07LogY ^ 2) 1 5 = q11EdgeS001G015082P07LogH1 := by
  have hBridge1 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt2 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge6 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge8 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogH1 = N3.frac (166577988247976907576131751836879532772763159366781619754614187433692452556903886576011726090694661) (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P07LogH2 = N3.frac (99969039381882936230816362197583073491009192901157946356514517425204817824) (496342648709496177350162379540600536982834015319197586722938199393163206495) := rfl
  have hInt19 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496342648709496177350162379540600536982834015319197586722938199393163206495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9812896988359806650929 : Int) * (99969039381882936230816362197583073491009192901157946356514517425204817824 : Int) * (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 : Int) = (980985885479701971964558560952922912545634158351142291604223844224658798464549871865129005358496 : Int) * 1000903324304613320919601 * 496342648709496177350162379540600536982834015319197586722938199393163206495 := rfl
  have hBridge23 : ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH2) = N3.frac (980985885479701971964558560952922912545634158351142291604223844224658798464549871865129005358496) (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 + (980985885479701971964558560952922912545634158351142291604223844224658798464549871865129005358496 : Int) * 3) * (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 : Int) = (166577988247976907576131751836879532772763159366781619754614187433692452556903886576011726090694661 : Int) * 3 * 496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH2)) = N3.frac (166577988247976907576131751836879532772763159366781619754614187433692452556903886576011726090694661) (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166577988247976907576131751836879532772763159366781619754614187433692452556903886576011726090694661 : Int) * 496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 = (166577988247976907576131751836879532772763159366781619754614187433692452556903886576011726090694661 : Int) * 496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH2)) = q11EdgeS001G015082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 1 4 q11EdgeS001G015082P07LogH2 q11EdgeS001G015082P07LogH1 q11EdgeS001G015082P07LogH2_exact hBridge32
theorem q11EdgeS001G015082P07LogH0_exact : hsum (q11EdgeS001G015082P07LogY ^ 2) 0 6 = q11EdgeS001G015082P07LogH0 := by
  have hBridge1 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt2 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge6 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge8 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P07LogH0 = N3.frac (498874383117712684423198347322730457783596976724903170590174956840530781408879137734419494668546930263655948492655619000564) (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P07LogH1 = N3.frac (166577988247976907576131751836879532772763159366781619754614187433692452556903886576011726090694661) (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495) := rfl
  have hInt19 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9812896988359806650929 : Int) * (166577988247976907576131751836879532772763159366781619754614187433692452556903886576011726090694661 : Int) * (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 : Int) = (1634612639205607861517372539765976767189980263584649553304889649907369794989000605797922910234317113909106403685550990069 : Int) * 1000903324304613320919601 * 496791007087491616812501579827779829580652575625291432389029890768403381275318010112439791256008495 := rfl
  have hBridge23 : ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH1) = N3.frac (1634612639205607861517372539765976767189980263584649553304889649907369794989000605797922910234317113909106403685550990069) (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 + (1634612639205607861517372539765976767189980263584649553304889649907369794989000605797922910234317113909106403685550990069 : Int) * 1) * (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 : Int) = (498874383117712684423198347322730457783596976724903170590174956840530781408879137734419494668546930263655948492655619000564 : Int) * 1 * 497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH1)) = N3.frac (498874383117712684423198347322730457783596976724903170590174956840530781408879137734419494668546930263655948492655619000564) (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (498874383117712684423198347322730457783596976724903170590174956840530781408879137734419494668546930263655948492655619000564 : Int) * 497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 = (498874383117712684423198347322730457783596976724903170590174956840530781408879137734419494668546930263655948492655619000564 : Int) * 497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P07LogY ^ 2) * q11EdgeS001G015082P07LogH1)) = q11EdgeS001G015082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 0 5 q11EdgeS001G015082P07LogH1 q11EdgeS001G015082P07LogH0 q11EdgeS001G015082P07LogH1_exact hBridge32
theorem q11EdgeS001G015082P07LogP0_exact : (q11EdgeS001G015082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P07LogP0 := by
  have hBridge1 : q11EdgeS001G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P07LogP1_exact : (q11EdgeS001G015082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P07LogP1 := by
  have hBridge1 : q11EdgeS001G015082P07LogP1 = N3.frac (9812896988359806650929) (1000903324304613320919601) := rfl
  have hBridge2 : q11EdgeS001G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt4 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge8 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge10 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9812896988359806650929 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1 * 1000903324304613320919601 := rfl
  have hBridge15 : (q11EdgeS001G015082P07LogP0 * (q11EdgeS001G015082P07LogY ^ 2)) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9812896988359806650929 : Int) * 1000903324304613320919601 = (9812896988359806650929 : Int) * 1000903324304613320919601 := rfl
  have hBridge19 : (q11EdgeS001G015082P07LogP0 * (q11EdgeS001G015082P07LogY ^ 2)) = q11EdgeS001G015082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 0 q11EdgeS001G015082P07LogP0 q11EdgeS001G015082P07LogP1 q11EdgeS001G015082P07LogP0_exact hBridge19
theorem q11EdgeS001G015082P07LogP2_exact : (q11EdgeS001G015082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P07LogP2 := by
  have hBridge1 : q11EdgeS001G015082P07LogP2 = N3.frac (96292947304160963346456563829756743256563041) (1001807464604025946979004030589115828216305999201) := rfl
  have hBridge2 : q11EdgeS001G015082P07LogP1 = N3.frac (9812896988359806650929) (1000903324304613320919601) := rfl
  have hBridge3 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt4 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge8 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge10 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge9.trans hBridge8
  have hInt11 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001807464604025946979004030589115828216305999201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9812896988359806650929 : Int) * (9812896988359806650929 : Int) * (1001807464604025946979004030589115828216305999201 : Int) = (96292947304160963346456563829756743256563041 : Int) * 1000903324304613320919601 * 1000903324304613320919601 := rfl
  have hBridge15 : (q11EdgeS001G015082P07LogP1 * (q11EdgeS001G015082P07LogY ^ 2)) = N3.frac (96292947304160963346456563829756743256563041) (1001807464604025946979004030589115828216305999201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001807464604025946979004030589115828216305999201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001807464604025946979004030589115828216305999201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96292947304160963346456563829756743256563041 : Int) * 1001807464604025946979004030589115828216305999201 = (96292947304160963346456563829756743256563041 : Int) * 1001807464604025946979004030589115828216305999201 := rfl
  have hBridge19 : (q11EdgeS001G015082P07LogP1 * (q11EdgeS001G015082P07LogY ^ 2)) = q11EdgeS001G015082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 1 q11EdgeS001G015082P07LogP1 q11EdgeS001G015082P07LogP2 q11EdgeS001G015082P07LogP1_exact hBridge19
theorem q11EdgeS001G015082P07LogP3_exact : (q11EdgeS001G015082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P07LogP3 := by
  have hBridge1 : q11EdgeS001G015082P07LogP3 = N3.frac (944912772601290679967214851005876551225970868164918560781369715089) (1002712421635345812828610867758788963601684879432722397420077170491238801) := rfl
  have hBridge2 : q11EdgeS001G015082P07LogP2 = N3.frac (96292947304160963346456563829756743256563041) (1001807464604025946979004030589115828216305999201) := rfl
  have hBridge3 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt4 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge8 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge10 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge9.trans hBridge8
  have hInt11 : (1001807464604025946979004030589115828216305999201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002712421635345812828610867758788963601684879432722397420077170491238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96292947304160963346456563829756743256563041 : Int) * (9812896988359806650929 : Int) * (1002712421635345812828610867758788963601684879432722397420077170491238801 : Int) = (944912772601290679967214851005876551225970868164918560781369715089 : Int) * 1001807464604025946979004030589115828216305999201 * 1000903324304613320919601 := rfl
  have hBridge15 : (q11EdgeS001G015082P07LogP2 * (q11EdgeS001G015082P07LogY ^ 2)) = N3.frac (944912772601290679967214851005876551225970868164918560781369715089) (1002712421635345812828610867758788963601684879432722397420077170491238801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002712421635345812828610867758788963601684879432722397420077170491238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002712421635345812828610867758788963601684879432722397420077170491238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (944912772601290679967214851005876551225970868164918560781369715089 : Int) * 1002712421635345812828610867758788963601684879432722397420077170491238801 = (944912772601290679967214851005876551225970868164918560781369715089 : Int) * 1002712421635345812828610867758788963601684879432722397420077170491238801 := rfl
  have hBridge19 : (q11EdgeS001G015082P07LogP2 * (q11EdgeS001G015082P07LogY ^ 2)) = q11EdgeS001G015082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 2 q11EdgeS001G015082P07LogP2 q11EdgeS001G015082P07LogP3 q11EdgeS001G015082P07LogP2_exact hBridge19
theorem q11EdgeS001G015082P07LogP4_exact : (q11EdgeS001G015082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P07LogP4 := by
  have hBridge1 : q11EdgeS001G015082P07LogP4 = N3.frac (9272331700521920138492460701166259506885373408385903719517735735114041614495520007167681) (1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401) := rfl
  have hBridge2 : q11EdgeS001G015082P07LogP3 = N3.frac (944912772601290679967214851005876551225970868164918560781369715089) (1002712421635345812828610867758788963601684879432722397420077170491238801) := rfl
  have hBridge3 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt4 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge8 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge10 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge9.trans hBridge8
  have hInt11 : (1002712421635345812828610867758788963601684879432722397420077170491238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (944912772601290679967214851005876551225970868164918560781369715089 : Int) * (9812896988359806650929 : Int) * (1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401 : Int) = (9272331700521920138492460701166259506885373408385903719517735735114041614495520007167681 : Int) * 1002712421635345812828610867758788963601684879432722397420077170491238801 * 1000903324304613320919601 := rfl
  have hBridge15 : (q11EdgeS001G015082P07LogP3 * (q11EdgeS001G015082P07LogY ^ 2)) = N3.frac (9272331700521920138492460701166259506885373408385903719517735735114041614495520007167681) (1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9272331700521920138492460701166259506885373408385903719517735735114041614495520007167681 : Int) * 1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401 = (9272331700521920138492460701166259506885373408385903719517735735114041614495520007167681 : Int) * 1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401 := rfl
  have hBridge19 : (q11EdgeS001G015082P07LogP3 * (q11EdgeS001G015082P07LogY ^ 2)) = q11EdgeS001G015082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 3 q11EdgeS001G015082P07LogP3 q11EdgeS001G015082P07LogP4 q11EdgeS001G015082P07LogP3_exact hBridge19
theorem q11EdgeS001G015082P07LogP5_exact : (q11EdgeS001G015082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P07LogP5 := by
  have hBridge1 : q11EdgeS001G015082P07LogP5 = N3.frac (90988435819124714770456801961566128146144624897991861772880511628613265461258392597022644449498145375537425649) (1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001) := rfl
  have hBridge2 : q11EdgeS001G015082P07LogP4 = N3.frac (9272331700521920138492460701166259506885373408385903719517735735114041614495520007167681) (1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401) := rfl
  have hBridge3 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt4 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge8 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge10 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge9.trans hBridge8
  have hInt11 : (1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9272331700521920138492460701166259506885373408385903719517735735114041614495520007167681 : Int) * (9812896988359806650929 : Int) * (1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001 : Int) = (90988435819124714770456801961566128146144624897991861772880511628613265461258392597022644449498145375537425649 : Int) * 1003618196136346700631316322884403696122530455808669560381878567208895719748117192146343012638401 * 1000903324304613320919601 := rfl
  have hBridge15 : (q11EdgeS001G015082P07LogP4 * (q11EdgeS001G015082P07LogY ^ 2)) = N3.frac (90988435819124714770456801961566128146144624897991861772880511628613265461258392597022644449498145375537425649) (1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90988435819124714770456801961566128146144624897991861772880511628613265461258392597022644449498145375537425649 : Int) * 1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001 = (90988435819124714770456801961566128146144624897991861772880511628613265461258392597022644449498145375537425649 : Int) * 1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001 := rfl
  have hBridge19 : (q11EdgeS001G015082P07LogP4 * (q11EdgeS001G015082P07LogY ^ 2)) = q11EdgeS001G015082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 4 q11EdgeS001G015082P07LogP4 q11EdgeS001G015082P07LogP5 q11EdgeS001G015082P07LogP4_exact hBridge19
theorem q11EdgeS001G015082P07LogP6_exact : (q11EdgeS001G015082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P07LogP6 := by
  have hBridge1 : q11EdgeS001G015082P07LogP6 = N3.frac (892860147825058470732722189782495191553383519817924088587432912686315724588010289899202816124503833263346391594714935338265034277921) (1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601) := rfl
  have hBridge2 : q11EdgeS001G015082P07LogP5 = N3.frac (90988435819124714770456801961566128146144624897991861772880511628613265461258392597022644449498145375537425649) (1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001) := rfl
  have hBridge3 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hInt4 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge8 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge10 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge9.trans hBridge8
  have hInt11 : (1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90988435819124714770456801961566128146144624897991861772880511628613265461258392597022644449498145375537425649 : Int) * (9812896988359806650929 : Int) * (1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601 : Int) = (892860147825058470732722189782495191553383519817924088587432912686315724588010289899202816124503833263346391594714935338265034277921 : Int) * 1004524788845468841538749444005988850538195952447108123306808216546713962856343711370952670218813359898478468866606198001 * 1000903324304613320919601 := rfl
  have hBridge15 : (q11EdgeS001G015082P07LogP5 * (q11EdgeS001G015082P07LogY ^ 2)) = N3.frac (892860147825058470732722189782495191553383519817924088587432912686315724588010289899202816124503833263346391594714935338265034277921) (1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (892860147825058470732722189782495191553383519817924088587432912686315724588010289899202816124503833263346391594714935338265034277921 : Int) * 1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601 = (892860147825058470732722189782495191553383519817924088587432912686315724588010289899202816124503833263346391594714935338265034277921 : Int) * 1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601 := rfl
  have hBridge19 : (q11EdgeS001G015082P07LogP5 * (q11EdgeS001G015082P07LogY ^ 2)) = q11EdgeS001G015082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07LogY ^ 2) 5 q11EdgeS001G015082P07LogP5 q11EdgeS001G015082P07LogP6 q11EdgeS001G015082P07LogP5_exact hBridge19
def q11EdgeS001G015082P07LogPositive : QI := ⟨((543670530895 : Rat) / 1099511627776), ((271835265449 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P07LogPositive_exact : logPos q11EdgeS001G015082P07LogArgument q11EdgeS001G015082P07LogK = q11EdgeS001G015082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P07LogArgument q11EdgeS001G015082P07LogK q11EdgeS001G015082P07LogDown q11EdgeS001G015082P07LogUp q11EdgeS001G015082P07LogY q11EdgeS001G015082P07LogH0 q11EdgeS001G015082P07LogP6 q11EdgeS001G015082P07LogPositive
    q11EdgeS001G015082P07LogDown_exact q11EdgeS001G015082P07LogUp_exact q11EdgeS001G015082P07LogY_exact q11EdgeS001G015082P07LogH0_exact q11EdgeS001G015082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P07LogDown = N3.frac (450695746311) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082P07LogUp = N3.frac (901391492623) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082P07LogY = N3.frac (-99060067577) (1000451560199) := rfl
  have hBridge7 : q11EdgeS001G015082P07LogH0 = N3.frac (498874383117712684423198347322730457783596976724903170590174956840530781408879137734419494668546930263655948492655619000564) (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495) := rfl
  have hBridge8 : q11EdgeS001G015082P07LogP6 = N3.frac (892860147825058470732722189782495191553383519817924088587432912686315724588010289899202816124503833263346391594714935338265034277921) (1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450695746311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450695746310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000451560199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000451560198 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99060067577 : Int) * 1 < (0 : Int) * 1000451560199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99060067576 rfl
  have hBridge16 : q11EdgeS001G015082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082P07LogY) = N3.frac (99060067577) (1000451560199) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99060067577) (1000451560199))
  have hInt18 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99060067577 : Int) * (498874383117712684423198347322730457783596976724903170590174956840530781408879137734419494668546930263655948492655619000564 : Int) * (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 : Int) = (-49418530104074806464632103552264396176199262156501804217444290196876037618912182651797085820732450128313664684760496906384635041113428 : Int) * 1000451560199 * 497239770478507076561680974782964481016406996461318521036870067190623411613890137128621571758312613149746842088970068010495 := rfl
  have hBridge22 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0) = N3.frac (-49418530104074806464632103552264396176199262156501804217444290196876037618912182651797085820732450128313664684760496906384635041113428) (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-49418530104074806464632103552264396176199262156501804217444290196876037618912182651797085820732450128313664684760496906384635041113428 : Int) * (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 : Int) = (-98837060208149612929264207104528792352398524313003608434888580393752075237824365303594171641464900256627329369520993812769270082226856 : Int) * 1 * 497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) = N3.frac (-98837060208149612929264207104528792352398524313003608434888580393752075237824365303594171641464900256627329369520993812769270082226856) (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1005886213666359127232122416643759398886742535177058364031372109530366639005612129844892034028423559975769237361124648075702815172383830597999070293883162599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99060067577 : Int) * (892860147825058470732722189782495191553383519817924088587432912686315724588010289899202816124503833263346391594714935338265034277921 : Int) * (1005886213666359127232122416643759398886742535177058364031372109530366639005612129844892034028423559975769237361124648075702815172383830597999070293883162599 : Int) = (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417 : Int) * 1000451560199 * 1005432200501819517710842824433500485345313408870431463634437481677887113446764573258285372607170277016652712535938030104177304877861899607917601 := rfl
  have hBridge32 : ((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) = N3.frac (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417) (1005886213666359127232122416643759398886742535177058364031372109530366639005612129844892034028423559975769237361124648075702815172383830597999070293883162599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000451560199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99060067577 : Int) * (-99060067577 : Int) * (1000903324304613320919601 : Int) = (9812896988359806650929 : Int) * 1000451560199 * 1000451560199 := rfl
  have hBridge37 : (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) = N3.frac (9812896988359806650929) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082P07LogY ^ 2) = (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogY) := pow_two q11EdgeS001G015082P07LogY
  have hBridge39 : (q11EdgeS001G015082P07LogY ^ 2) = N3.frac (9812896988359806650929) (1000903324304613320919601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1000903324304613320919601 - (9812896988359806650929 : Int) * 1) * (1000903324304613320919601 : Int) = (991090427316253514268672 : Int) * 1 * 1000903324304613320919601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2)) = N3.frac (991090427316253514268672) (1000903324304613320919601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1005886213666359127232122416643759398886742535177058364031372109530366639005612129844892034028423559975769237361124648075702815172383830597999070293883162599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1000903324304613320919601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (996024464227593906166997786593001666352315676712492705481105284586484618288340623347985265719869271192056142471021197941352694851032615537037484031609929728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (991090427316253514268672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417 : Int) * 1000903324304613320919601 * (996024464227593906166997786593001666352315676712492705481105284586484618288340623347985265719869271192056142471021197941352694851032615537037484031609929728 : Int) = (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417 : Int) * 1005886213666359127232122416643759398886742535177058364031372109530366639005612129844892034028423559975769237361124648075702815172383830597999070293883162599 * (991090427316253514268672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))) = N3.frac (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417) (996024464227593906166997786593001666352315676712492705481105284586484618288340623347985265719869271192056142471021197941352694851032615537037484031609929728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (996024464227593906166997786593001666352315676712492705481105284586484618288340623347985265719869271192056142471021197941352694851032615537037484031609929728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417 : Int) * (498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864 : Int) = (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417 : Int) * 1 * 996024464227593906166997786593001666352315676712492705481105284586484618288340623347985265719869271192056142471021197941352694851032615537037484031609929728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2)))) = N3.frac (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417) (498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G015082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G015082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G015082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901391492623 : Int) * 549755813888 - (450695746311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G015082P07LogUp - q11EdgeS001G015082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901391492622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450695746311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (901391492622 : Int) = (1 : Int) * 1099511627776 * (450695746311 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082P07LogUp - q11EdgeS001G015082P07LogDown) / q11EdgeS001G015082P07LogDown) = N3.frac (1) (901391492622) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-98837060208149612929264207104528792352398524313003608434888580393752075237824365303594171641464900256627329369520993812769270082226856 : Int) * 498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864 - (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417 : Int) * 497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505) * (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) = (-16326077372744139784579229646429233053658671343505972241890894714744374263236847107094278094472032152466958396033455155717582802554796188457363581934419099677 : Int) * 497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 * 498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) = N3.frac (-16326077372744139784579229646429233053658671343505972241890894714744374263236847107094278094472032152466958396033455155717582802554796188457363581934419099677) (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16326077372744139784579229646429233053658671343505972241890894714744374263236847107094278094472032152466958396033455155717582802554796188457363581934419099677 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560) * (7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 : Int) = (3874895613858511252627161966631575542153716758668210682187748373596809834233775203604492298896299762321866623138684805003916530397627006110091969760586205973138029517274227 : Int) * 82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) + ((q11EdgeS001G015082P07LogK : Rat) * L2.lo)) = N3.frac (3874895613858511252627161966631575542153716758668210682187748373596809834233775203604492298896299762321866623138684805003916530397627006110091969760586205973138029517274227) (7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-98837060208149612929264207104528792352398524313003608434888580393752075237824365303594171641464900256627329369520993812769270082226856 : Int) * 498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864 + (88446786580360501684759736825021392606955731076161678951327238803660376280846019801386391483722054968662633988531566290659719649507075659067417 : Int) * 497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505) * (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) = (-16326077372714952345007710680873262340506414283945676850635761360690436274431639182921598907937574643277330117893796486501367385678878480973026246966926852067 : Int) * 497464304168215065542396075679711990439264696926905586324031861924501152892572564270107509403851489573244951789783384910110862656288505 * 498012232113796953083498893296500833176157838356246352740552642293242309144170311673992632859934635596028071235510598970676347425516307768518742015804964864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) = N3.frac (-16326077372714952345007710680873262340506414283945676850635761360690436274431639182921598907937574643277330117893796486501367385678878480973026246966926852067) (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901391492622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16326077372714952345007710680873262340506414283945676850635761360690436274431639182921598907937574643277330117893796486501367385678878480973026246966926852067 : Int) * 901391492622 + (1 : Int) * 82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560) * (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) = (-16326077372623791047201635792800767934254761847907886704605322483005468948316323126482648722770770595776805121449723011747907489994052622633053689411055599587 : Int) * 82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 * 901391492622 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) + ((q11EdgeS001G015082P07LogUp - q11EdgeS001G015082P07LogDown) / q11EdgeS001G015082P07LogDown)) = N3.frac (-16326077372623791047201635792800767934254761847907886704605322483005468948316323126482648722770770595776805121449723011747907489994052622633053689411055599587) (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16326077372623791047201635792800767934254761847907886704605322483005468948316323126482648722770770595776805121449723011747907489994052622633053689411055599587 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560) * (7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 : Int) = (3874895613869988602619891713633914105754513154255369664918579355334679665616785606912408401564113030803727934002715772605980657777483384155600496548208056070012799913755533 : Int) * 82172018298776497258777317393922637474066043328780648202191185978384981008788101426208784421889214873344631753859248830161597325210190781805592432607819202560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) + ((q11EdgeS001G015082P07LogUp - q11EdgeS001G015082P07LogDown) / q11EdgeS001G015082P07LogDown)) + ((q11EdgeS001G015082P07LogK : Rat) * L2.hi)) = N3.frac (3874895613869988602619891713633914105754513154255369664918579355334679665616785606912408401564113030803727934002715772605980657777483384155600496548208056070012799913755533) (7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543670530895 : Int) * 7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 ≤ (3874895613858511252627161966631575542153716758668210682187748373596809834233775203604492298896299762321866623138684805003916530397627006110091969760586205973138029517274227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3127501299605499959426275876667300586964831110324255715842997053818807787725059885977175431133303259948642000311225897261258662060065400077482151891888965267320839342129152 rfl
  have hInt115 : (3874895613858511252627161966631575542153716758668210682187748373596809834233775203604492298896299762321866623138684805003916530397627006110091969760586205973138029517274227 : Int) * 1099511627776 < ((543670530895 : Int)+1) * 7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4709033038275254249975552640666935317162866198099802073214847678311717897469728229162669884980093849402004185931759716577089471523975316265977209433167034732679160657870847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) + ((q11EdgeS001G015082P07LogK : Rat) * L2.lo))) = N3.frac (543670530895) 1099511627776 := root129_rdn_cert (543670530895 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543670530898 : Int)-1) * 7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 < (3874895613869988602619891713633914105754513154255369664918579355334679665616785606912408401564113030803727934002715772605980657777483384155600496548208056070012799913755533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73912396905137432820549385368177540700232879152386529464695236294174269564572646426787829808755279635191824843102782547458492804693661336364077201219054328738502156484607 rfl
  have hInt119 : (3874895613869988602619891713633914105754513154255369664918579355334679665616785606912408401564113030803727934002715772605980657777483384155600496548208056070012799913755533 : Int) * 1099511627776 ≤ (543670530898 : Int) * 7836534337880754209401828517334235904127697308424057789057844732130525685194788115139845316113397109350646186242985613838348133584040716343459361325056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7762621940975616776581279131966058363427464429271671259593149495836351415630215468713057486304641829715454361399882831290889640779347055007095284123836945671261497843515392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) + ((q11EdgeS001G015082P07LogUp - q11EdgeS001G015082P07LogDown) / q11EdgeS001G015082P07LogDown)) + ((q11EdgeS001G015082P07LogK : Rat) * L2.hi))) = N3.frac (543670530898) 1099511627776 := root129_rup_cert (543670530898 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082P07LogPositive.lo = N3.frac (543670530895) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G015082P07LogPositive.hi = N3.frac (271835265449) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543670530895 : Int) * 1099511627776 = (543670530895 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) + ((q11EdgeS001G015082P07LogK : Rat) * L2.lo))) = q11EdgeS001G015082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543670530898 : Int) * 549755813888 = (271835265449 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082P07LogY * q11EdgeS001G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P07LogY) * q11EdgeS001G015082P07LogP6) / ((1 : Rat) - (q11EdgeS001G015082P07LogY ^ 2))))) + ((q11EdgeS001G015082P07LogUp - q11EdgeS001G015082P07LogDown) / q11EdgeS001G015082P07LogDown)) + ((q11EdgeS001G015082P07LogK : Rat) * L2.hi))) = q11EdgeS001G015082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082P07LogValue : QI := ⟨((543670530895 : Rat) / 1099511627776), ((271835265449 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P07LogValue_exact : logI q11EdgeS001G015082P07LogArgument = q11EdgeS001G015082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P07LogArgument q11EdgeS001G015082P07LogK q11EdgeS001G015082P07LogPositive q11EdgeS001G015082P07LogValue q11EdgeS001G015082P07LogK_exact q11EdgeS001G015082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P07LogArgument = N3.frac (642803222111336797241567886506854137795529) (392043647442748786504936314518414250390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392043647442748786504936314518414250390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392043647442748786504936314518414250390624 rfl
  have hInt7 : (0 : Int) * 392043647442748786504936314518414250390625 < (642803222111336797241567886506854137795529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642803222111336797241567886506854137795528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P07LogPositive.lo = N3.frac (543670530895) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G015082P07LogPositive.hi = N3.frac (271835265449) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G015082P07LogValue.lo = N3.frac (543670530895) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G015082P07LogValue.hi = N3.frac (271835265449) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543670530895 : Int) * 1099511627776 = (543670530895 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G015082P07LogPositive.lo = q11EdgeS001G015082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271835265449 : Int) * 549755813888 = (271835265449 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G015082P07LogPositive.hi = q11EdgeS001G015082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P07AtanMagnitude : Rat := ((799429064249770136227 : Rat) / 60962228831250000000)
def q11EdgeS001G015082P07AtanReduced : Rat := ((60962228831250000000 : Rat) / 799429064249770136227)
def q11EdgeS001G015082P07AtanRatio : Rat := ((60962228831250000000 : Rat) / 799429064249770136227)
def q11EdgeS001G015082P07AtanDown : Rat := ((20961421861 : Rat) / 274877906944)
def q11EdgeS001G015082P07AtanUp : Rat := ((83845687445 : Rat) / 1099511627776)
def q11EdgeS001G015082P07AtanIndex : Nat := 0
theorem q11EdgeS001G015082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P07AtanArgument = q11EdgeS001G015082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P07AtanArgument = N3.frac (799429064249770136227) (60962228831250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60962228831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60962228831249999999 rfl
  have hInt5 : (0 : Int) * 60962228831250000000 ≤ (799429064249770136227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799429064249770136227 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P07AtanMagnitude = N3.frac (799429064249770136227) (60962228831250000000) := rfl
  have hInt8 : (60962228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60962228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799429064249770136227 : Int) * 60962228831250000000 = (799429064249770136227 : Int) * 60962228831250000000 := rfl
  have hBridge11 : q11EdgeS001G015082P07AtanArgument = q11EdgeS001G015082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P07AtanMagnitude = q11EdgeS001G015082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P07AtanMagnitude = N3.frac (799429064249770136227) (60962228831250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60962228831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60962228831249999999 rfl
  have hInt5 : (1 : Int) * 60962228831250000000 < (799429064249770136227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738466835418520136226 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60962228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60962228831250000000 * (799429064249770136227 : Int) = (60962228831250000000 : Int) * 1 * (799429064249770136227 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P07AtanMagnitude) = N3.frac (60962228831250000000) (799429064249770136227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P07AtanReduced = N3.frac (60962228831250000000) (799429064249770136227) := rfl
  have hInt14 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60962228831250000000 : Int) * 799429064249770136227 = (60962228831250000000 : Int) * 799429064249770136227 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P07AtanMagnitude) = q11EdgeS001G015082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P07AtanIndex_exact : atIdx q11EdgeS001G015082P07AtanReduced = q11EdgeS001G015082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P07AtanReduced = N3.frac (60962228831250000000) (799429064249770136227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799429064249770136227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799429064249770136226 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60962228831250000000 : Int) * 8 < (1 : Int) * 799429064249770136227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311731233599770136226 rfl
  have hBridge13 : q11EdgeS001G015082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P07AtanIndex]
theorem q11EdgeS001G015082P07AtanRatio_exact : (q11EdgeS001G015082P07AtanReduced - (q11EdgeS001G015082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P07AtanReduced * ((q11EdgeS001G015082P07AtanIndex : Rat) / 4)) = q11EdgeS001G015082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P07AtanReduced = N3.frac (60962228831250000000) (799429064249770136227) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60962228831250000000 : Int) * 1 - (0 : Int) * 799429064249770136227) * (799429064249770136227 : Int) = (60962228831250000000 : Int) * 799429064249770136227 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P07AtanReduced - ((q11EdgeS001G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (60962228831250000000) (799429064249770136227) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60962228831250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799429064249770136227 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P07AtanReduced * ((q11EdgeS001G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P07AtanReduced * ((q11EdgeS001G015082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60962228831250000000 : Int) * 1 * (799429064249770136227 : Int) = (60962228831250000000 : Int) * 799429064249770136227 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P07AtanReduced - ((q11EdgeS001G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P07AtanReduced * ((q11EdgeS001G015082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60962228831250000000) (799429064249770136227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P07AtanRatio = N3.frac (60962228831250000000) (799429064249770136227) := rfl
  have hInt35 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799429064249770136227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60962228831250000000 : Int) * 799429064249770136227 = (60962228831250000000 : Int) * 799429064249770136227 := rfl
  have hBridge38 : ((q11EdgeS001G015082P07AtanReduced - ((q11EdgeS001G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P07AtanReduced * ((q11EdgeS001G015082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P07AtanDown_exact : rdn q11EdgeS001G015082P07AtanRatio = q11EdgeS001G015082P07AtanDown := by
  have hBridge1 : q11EdgeS001G015082P07AtanRatio = N3.frac (60962228831250000000) (799429064249770136227) := rfl
  have hInt2 : 0 < (799429064249770136227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83845687444 : Int) * 799429064249770136227 ≤ (60962228831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365064325865656566212 rfl
  have hInt4 : (60962228831250000000 : Int) * 1099511627776 < ((83845687444 : Int)+1) * 799429064249770136227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434364738384113570014 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P07AtanRatio) = N3.frac (83845687444) 1099511627776 := root129_rdn_cert (83845687444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83845687444 : Int) * 274877906944 = (20961421861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P07AtanRatio) = q11EdgeS001G015082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P07AtanUp_exact : rup q11EdgeS001G015082P07AtanRatio = q11EdgeS001G015082P07AtanUp := by
  have hBridge1 : q11EdgeS001G015082P07AtanRatio = N3.frac (60962228831250000000) (799429064249770136227) := rfl
  have hInt2 : 0 < (799429064249770136227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83845687445 : Int)-1) * 799429064249770136227 < (60962228831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365064325865656566211 rfl
  have hInt4 : (60962228831250000000 : Int) * 1099511627776 ≤ (83845687445 : Int) * 799429064249770136227 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434364738384113570015 rfl
  have hBridge5 : (rup q11EdgeS001G015082P07AtanRatio) = N3.frac (83845687445) 1099511627776 := root129_rup_cert (83845687445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P07AtanUp = N3.frac (83845687445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83845687445 : Int) * 1099511627776 = (83845687445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P07AtanRatio) = q11EdgeS001G015082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P07AtanH0 : Rat := ((8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G015082P07AtanH1 : Rat := ((37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G015082P07AtanH2 : Rat := ((297695808367084059041406978637623677826269528839695654387227185475241133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G015082P07AtanH3 : Rat := ((562645948520164162568460497833744993292965092175 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G015082P07AtanH4 : Rat := ((827182070127144279280607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G015082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P07AtanP1 : Rat := ((439381206434808703321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G015082P07AtanP2 : Rat := ((193055844568107981078012978735689396429041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G015082P07AtanP3 : Rat := ((84825109895626195309482075203381589271677980449766444997545161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G015082P07AtanP4 : Rat := ((37270559121905467863050329070081091387661088879245310490584996206322644482548179681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G015082P07AtanP5 : Rat := ((16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G015082P07AtanP6 : Rat := ((7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G015082P07AtanH6_exact : hsum (-q11EdgeS001G015082P07AtanDown ^ 2) 6 0 = q11EdgeS001G015082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge8 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (-439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P07AtanH5_exact : hsum (-q11EdgeS001G015082P07AtanDown ^ 2) 5 1 = q11EdgeS001G015082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge8 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (-439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-439381206434808703321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH6)) = q11EdgeS001G015082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P07AtanDown ^ 2) 5 0 q11EdgeS001G015082P07AtanH6 q11EdgeS001G015082P07AtanH5 q11EdgeS001G015082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1dc716474400ad3b : q11EdgeS001G015082P07AtanH4 = N3.frac (827182070127144279280607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanH4_exact : hsum (-q11EdgeS001G015082P07AtanDown ^ 2) 4 2 = q11EdgeS001G015082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge8 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (-439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P07AtanH4 = N3.frac (827182070127144279280607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1dc716474400ad3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-439381206434808703321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-439381206434808703321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH5) = N3.frac (-439381206434808703321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-439381206434808703321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827182070127144279280607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH5)) = N3.frac (827182070127144279280607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827182070127144279280607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827182070127144279280607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH5)) = q11EdgeS001G015082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P07AtanDown ^ 2) 4 1 q11EdgeS001G015082P07AtanH5 q11EdgeS001G015082P07AtanH4 q11EdgeS001G015082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b10320aa312016ac : q11EdgeS001G015082P07AtanH3 = N3.frac (562645948520164162568460497833744993292965092175) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanH3_exact : hsum (-q11EdgeS001G015082P07AtanDown ^ 2) 3 3 = q11EdgeS001G015082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge8 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (-439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P07AtanH3 = N3.frac (562645948520164162568460497833744993292965092175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b10320aa312016ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P07AtanH4 = N3.frac (827182070127144279280607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1dc716474400ad3b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-439381206434808703321 : Int) * (827182070127144279280607 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-363448255913707190088678009750725816371795847 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH4) = N3.frac (-363448255913707190088678009750725816371795847) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-363448255913707190088678009750725816371795847 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562645948520164162568460497833744993292965092175 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH4)) = N3.frac (562645948520164162568460497833744993292965092175) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562645948520164162568460497833744993292965092175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562645948520164162568460497833744993292965092175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH4)) = q11EdgeS001G015082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P07AtanDown ^ 2) 3 2 q11EdgeS001G015082P07AtanH4 q11EdgeS001G015082P07AtanH3 q11EdgeS001G015082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0822980076b3f935 : q11EdgeS001G015082P07AtanH2 = N3.frac (297695808367084059041406978637623677826269528839695654387227185475241133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanH2_exact : hsum (-q11EdgeS001G015082P07AtanDown ^ 2) 2 4 = q11EdgeS001G015082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge8 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (-439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P07AtanH2 = N3.frac (297695808367084059041406978637623677826269528839695654387227185475241133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0822980076b3f935
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P07AtanH3 = N3.frac (562645948520164162568460497833744993292965092175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b10320aa312016ac
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-439381206434808703321 : Int) * (562645948520164162568460497833744993292965092175 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-247216055656447000372176929449997416603825703486842656649928993613175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH3) = N3.frac (-247216055656447000372176929449997416603825703486842656649928993613175) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-247216055656447000372176929449997416603825703486842656649928993613175 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297695808367084059041406978637623677826269528839695654387227185475241133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH3)) = N3.frac (297695808367084059041406978637623677826269528839695654387227185475241133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297695808367084059041406978637623677826269528839695654387227185475241133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297695808367084059041406978637623677826269528839695654387227185475241133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH3)) = q11EdgeS001G015082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P07AtanDown ^ 2) 2 3 q11EdgeS001G015082P07AtanH3 q11EdgeS001G015082P07AtanH2 q11EdgeS001G015082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81880b90dd832d37 : q11EdgeS001G015082P07AtanH1 = N3.frac (37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanH1_exact : hsum (-q11EdgeS001G015082P07AtanDown ^ 2) 1 5 = q11EdgeS001G015082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge8 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (-439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P07AtanH1 = N3.frac (37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_81880b90dd832d37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P07AtanH2 = N3.frac (297695808367084059041406978637623677826269528839695654387227185475241133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0822980076b3f935
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-439381206434808703321 : Int) * (297695808367084059041406978637623677826269528839695654387227185475241133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-130801943430915012985177324300218903166327262563044571043060752906485949499476360189532902693 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH2) = N3.frac (-130801943430915012985177324300218903166327262563044571043060752906485949499476360189532902693) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-130801943430915012985177324300218903166327262563044571043060752906485949499476360189532902693 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH2)) = N3.frac (37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH2)) = q11EdgeS001G015082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P07AtanDown ^ 2) 1 4 q11EdgeS001G015082P07AtanH2 q11EdgeS001G015082P07AtanH1 q11EdgeS001G015082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6f90a11cfa315ac : q11EdgeS001G015082P07AtanH0 = N3.frac (8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanH0_exact : hsum (-q11EdgeS001G015082P07AtanDown ^ 2) 0 6 = q11EdgeS001G015082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge8 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (-439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P07AtanH0 = N3.frac (8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a6f90a11cfa315ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P07AtanH1 = N3.frac (37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_81880b90dd832d37
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-439381206434808703321 : Int) * (37513622899230387861255698997505089513064808652383457340712814751162480470126985970079650605787 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-16482780887204314020013627294689266157315035967117222999591781967406618454716881479280578045089614822112977608718627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH1) = N3.frac (-16482780887204314020013627294689266157315035967117222999591781967406618454716881479280578045089614822112977608718627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-16482780887204314020013627294689266157315035967117222999591781967406618454716881479280578045089614822112977608718627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH1)) = N3.frac (8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P07AtanDown ^ 2)) * q11EdgeS001G015082P07AtanH1)) = q11EdgeS001G015082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P07AtanDown ^ 2) 0 5 q11EdgeS001G015082P07AtanH1 q11EdgeS001G015082P07AtanH0 q11EdgeS001G015082P07AtanH1_exact hBridge33
theorem q11EdgeS001G015082P07AtanP0_exact : (q11EdgeS001G015082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_178d2e6f2a234922 : q11EdgeS001G015082P07AtanP1 = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanP1_exact : (q11EdgeS001G015082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P07AtanP1 = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_178d2e6f2a234922
  have hBridge2 : q11EdgeS001G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge10 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (439381206434808703321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P07AtanP0 * (q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (439381206434808703321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (439381206434808703321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P07AtanP0 * (q11EdgeS001G015082P07AtanDown ^ 2)) = q11EdgeS001G015082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07AtanDown ^ 2) 0 q11EdgeS001G015082P07AtanP0 q11EdgeS001G015082P07AtanP1 q11EdgeS001G015082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_70dfa31db8746741 : q11EdgeS001G015082P07AtanP2 = N3.frac (193055844568107981078012978735689396429041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanP2_exact : (q11EdgeS001G015082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P07AtanP2 = N3.frac (193055844568107981078012978735689396429041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_70dfa31db8746741
  have hBridge2 : q11EdgeS001G015082P07AtanP1 = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_178d2e6f2a234922
  have hBridge3 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge10 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (439381206434808703321 : Int) * (439381206434808703321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (193055844568107981078012978735689396429041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P07AtanP1 * (q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (193055844568107981078012978735689396429041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193055844568107981078012978735689396429041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (193055844568107981078012978735689396429041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P07AtanP1 * (q11EdgeS001G015082P07AtanDown ^ 2)) = q11EdgeS001G015082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07AtanDown ^ 2) 1 q11EdgeS001G015082P07AtanP1 q11EdgeS001G015082P07AtanP2 q11EdgeS001G015082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2628f3a09c6bded6 : q11EdgeS001G015082P07AtanP3 = N3.frac (84825109895626195309482075203381589271677980449766444997545161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanP3_exact : (q11EdgeS001G015082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P07AtanP3 = N3.frac (84825109895626195309482075203381589271677980449766444997545161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2628f3a09c6bded6
  have hBridge2 : q11EdgeS001G015082P07AtanP2 = N3.frac (193055844568107981078012978735689396429041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_70dfa31db8746741
  have hBridge3 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge10 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193055844568107981078012978735689396429041 : Int) * (439381206434808703321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (84825109895626195309482075203381589271677980449766444997545161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P07AtanP2 * (q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (84825109895626195309482075203381589271677980449766444997545161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84825109895626195309482075203381589271677980449766444997545161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (84825109895626195309482075203381589271677980449766444997545161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P07AtanP2 * (q11EdgeS001G015082P07AtanDown ^ 2)) = q11EdgeS001G015082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07AtanDown ^ 2) 2 q11EdgeS001G015082P07AtanP2 q11EdgeS001G015082P07AtanP3 q11EdgeS001G015082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_adb67abc3a9b348c : q11EdgeS001G015082P07AtanP4 = N3.frac (37270559121905467863050329070081091387661088879245310490584996206322644482548179681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanP4_exact : (q11EdgeS001G015082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P07AtanP4 = N3.frac (37270559121905467863050329070081091387661088879245310490584996206322644482548179681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_adb67abc3a9b348c
  have hBridge2 : q11EdgeS001G015082P07AtanP3 = N3.frac (84825109895626195309482075203381589271677980449766444997545161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2628f3a09c6bded6
  have hBridge3 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge10 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84825109895626195309482075203381589271677980449766444997545161 : Int) * (439381206434808703321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (37270559121905467863050329070081091387661088879245310490584996206322644482548179681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P07AtanP3 * (q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (37270559121905467863050329070081091387661088879245310490584996206322644482548179681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37270559121905467863050329070081091387661088879245310490584996206322644482548179681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (37270559121905467863050329070081091387661088879245310490584996206322644482548179681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P07AtanP3 * (q11EdgeS001G015082P07AtanDown ^ 2)) = q11EdgeS001G015082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07AtanDown ^ 2) 3 q11EdgeS001G015082P07AtanP3 q11EdgeS001G015082P07AtanP4 q11EdgeS001G015082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac3842954e015f3b : q11EdgeS001G015082P07AtanP5 = N3.frac (16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanP5_exact : (q11EdgeS001G015082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P07AtanP5 = N3.frac (16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ac3842954e015f3b
  have hBridge2 : q11EdgeS001G015082P07AtanP4 = N3.frac (37270559121905467863050329070081091387661088879245310490584996206322644482548179681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_adb67abc3a9b348c
  have hBridge3 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge10 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37270559121905467863050329070081091387661088879245310490584996206322644482548179681 : Int) * (439381206434808703321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P07AtanP4 * (q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P07AtanP4 * (q11EdgeS001G015082P07AtanDown ^ 2)) = q11EdgeS001G015082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07AtanDown ^ 2) 4 q11EdgeS001G015082P07AtanP4 q11EdgeS001G015082P07AtanP5 q11EdgeS001G015082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3402a4d9d909bf83 : q11EdgeS001G015082P07AtanP6 = N3.frac (7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanP6_exact : (q11EdgeS001G015082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P07AtanP6 = N3.frac (7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3402a4d9d909bf83
  have hBridge2 : q11EdgeS001G015082P07AtanP5 = N3.frac (16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ac3842954e015f3b
  have hBridge3 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20961421861 : Int) * (20961421861 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (439381206434808703321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P07AtanDown ^ 2) = (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanDown) := pow_two q11EdgeS001G015082P07AtanDown
  have hBridge10 : (q11EdgeS001G015082P07AtanDown ^ 2) = N3.frac (439381206434808703321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16375983231482688971505681273781838842431053833625411487789273882120768937060118370558924307004529420601 : Int) * (439381206434808703321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P07AtanP5 * (q11EdgeS001G015082P07AtanDown ^ 2)) = N3.frac (7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P07AtanP5 * (q11EdgeS001G015082P07AtanDown ^ 2)) = q11EdgeS001G015082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P07AtanDown ^ 2) 5 q11EdgeS001G015082P07AtanP5 q11EdgeS001G015082P07AtanP6 q11EdgeS001G015082P07AtanP5_exact hBridge19
def q11EdgeS001G015082P07AtanSeries : QI := ⟨((175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Rat) / (45045 * 2 ^ 494)), ((175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G015082P07AtanShifted : QI := ⟨((175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Rat) / (45045 * 2 ^ 494)), ((175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G015082P07AtanPositive : QI := ⟨((65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063 : Rat) / (859165191650390625 * 2 ^ 494)), ((65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G015082P07AtanValue : QI := ⟨((1643425099425 : Rat) / 1099511627776), ((1643425099427 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ae64f6ced524b510 : q11EdgeS001G015082P07AtanSeries.lo = N3.frac (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce49fce45bf917c1 : q11EdgeS001G015082P07AtanSeries.hi = N3.frac (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanSeries_exact : atser q11EdgeS001G015082P07AtanRatio = q11EdgeS001G015082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P07AtanRatio q11EdgeS001G015082P07AtanDown q11EdgeS001G015082P07AtanUp q11EdgeS001G015082P07AtanH0 q11EdgeS001G015082P07AtanP6 q11EdgeS001G015082P07AtanSeries
    q11EdgeS001G015082P07AtanDown_exact q11EdgeS001G015082P07AtanUp_exact q11EdgeS001G015082P07AtanH0_exact q11EdgeS001G015082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P07AtanDown = N3.frac (20961421861) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G015082P07AtanUp = N3.frac (83845687445) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082P07AtanH0 = N3.frac (8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a6f90a11cfa315ac
  have hBridge7 : q11EdgeS001G015082P07AtanP6 = N3.frac (7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3402a4d9d909bf83
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20961421861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20961421861 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20961421861 : Int) * (8516514186019475090389165994392662098505265999793056071027960508389557502685147791555121457778424928640072396542101213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (178518246638345245731428415072420150729594418151682187003244260142801544540901023117919394111586864793343378533500261173052817393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanH0) = N3.frac (178518246638345245731428415072420150729594418151682187003244260142801544540901023117919394111586864793343378533500261173052817393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20961421861 : Int) * (7195299268805061082910493249884612923122793346185694804493316669631236894789876251205500586599861644239376579851316234515921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (150823703389567722730760346714424261054269232834122164040380329067203923854918269053503707599402663529134672957906792247806229201948981 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanP6) = N3.frac (150823703389567722730760346714424261054269232834122164040380329067203923854918269053503707599402663529134672957906792247806229201948981) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (150823703389567722730760346714424261054269232834122164040380329067203923854918269053503707599402663529134672957906792247806229201948981 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (150823703389567722730760346714424261054269232834122164040380329067203923854918269053503707599402663529134672957906792247806229201948981 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanP6) / (13 : Rat)) = N3.frac (150823703389567722730760346714424261054269232834122164040380329067203923854918269053503707599402663529134672957906792247806229201948981) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((178518246638345245731428415072420150729594418151682187003244260142801544540901023117919394111586864793343378533500261173052817393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (150823703389567722730760346714424261054269232834122164040380329067203923854918269053503707599402663529134672957906792247806229201948981 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanH0) - ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanP6) / (13 : Rat))) = N3.frac (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((178518246638345245731428415072420150729594418151682187003244260142801544540901023117919394111586864793343378533500261173052817393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (150823703389567722730760346714424261054269232834122164040380329067203923854918269053503707599402663529134672957906792247806229201948981 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (175349945577160809655710986936000619485968999966498205183236842726136447400630469802227923152553667763116713496300779883069959827612017941025697681040989 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanH0) + ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanP6) / (13 : Rat))) = N3.frac (175349945577160809655710986936000619485968999966498205183236842726136447400630469802227923152553667763116713496300779883069959827612017941025697681040989) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83845687445 : Int) * 274877906944 - (20961421861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G015082P07AtanUp - q11EdgeS001G015082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((175349945577160809655710986936000619485968999966498205183236842726136447400630469802227923152553667763116713496300779883069959827612017941025697681040989 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanH0) + ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P07AtanUp - q11EdgeS001G015082P07AtanDown)) = N3.frac (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P07AtanSeries.lo = N3.frac (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae64f6ced524b510
  have hBridge52 : q11EdgeS001G015082P07AtanSeries.hi = N3.frac (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce49fce45bf917c1
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanH0) - ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanP6) / (13 : Rat))) = q11EdgeS001G015082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanH0) + ((q11EdgeS001G015082P07AtanDown * q11EdgeS001G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P07AtanUp - q11EdgeS001G015082P07AtanDown)) = q11EdgeS001G015082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f8e1dd4d287653ed : q11EdgeS001G015082P07AtanShifted.lo = N3.frac (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88980f6b25df47db : q11EdgeS001G015082P07AtanShifted.hi = N3.frac (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanShifted_exact : atanS q11EdgeS001G015082P07AtanReduced = q11EdgeS001G015082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P07AtanReduced q11EdgeS001G015082P07AtanRatio q11EdgeS001G015082P07AtanIndex q11EdgeS001G015082P07AtanSeries q11EdgeS001G015082P07AtanShifted
    q11EdgeS001G015082P07AtanIndex_exact q11EdgeS001G015082P07AtanRatio_exact q11EdgeS001G015082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P07AtanSeries.lo = N3.frac (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae64f6ced524b510
  have hBridge5 : q11EdgeS001G015082P07AtanSeries.hi = N3.frac (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce49fce45bf917c1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P07AtanSeries.lo) = N3.frac (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P07AtanSeries.hi) = N3.frac (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P07AtanShifted.lo = N3.frac (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8e1dd4d287653ed
  have hBridge17 : q11EdgeS001G015082P07AtanShifted.hi = N3.frac (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88980f6b25df47db
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P07AtanSeries.lo) = q11EdgeS001G015082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P07AtanSeries.hi) = q11EdgeS001G015082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e06bbb3dd5cc5a1d : q11EdgeS001G015082P07AtanPositive.lo = N3.frac (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8967ec51c364e9c1 : q11EdgeS001G015082P07AtanPositive.hi = N3.frac (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P07AtanPositive_exact : atanP q11EdgeS001G015082P07AtanMagnitude = q11EdgeS001G015082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P07AtanMagnitude q11EdgeS001G015082P07AtanReduced q11EdgeS001G015082P07AtanShifted q11EdgeS001G015082P07AtanPositive
    q11EdgeS001G015082P07AtanReduced_exact q11EdgeS001G015082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P07AtanMagnitude = N3.frac (799429064249770136227) (60962228831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60962228831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60962228831249999999 rfl
  have hInt7 : (1 : Int) * 60962228831250000000 < (799429064249770136227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738466835418520136226 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P07AtanShifted.lo = N3.frac (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8e1dd4d287653ed
  have hBridge24 : q11EdgeS001G015082P07AtanShifted.hi = N3.frac (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88980f6b25df47db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (175349945579256198477208306128627454105253170478495630789135098215760749866044351193144275757752277419398408204184590941358232466653046173368798300530269 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P07AtanShifted.hi) = N3.frac (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (175349945577159764447446497231682095316766269006369099097453302259539647564950034079035608568949126982423049635842522979786361533541740643857328174602659 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P07AtanShifted.lo) = N3.frac (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P07AtanPositive.lo = N3.frac (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e06bbb3dd5cc5a1d
  have hBridge46 : q11EdgeS001G015082P07AtanPositive.hi = N3.frac (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8967ec51c364e9c1
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P07AtanShifted.hi) = q11EdgeS001G015082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P07AtanShifted.lo) = q11EdgeS001G015082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P07AtanValue_exact : atanI q11EdgeS001G015082P07AtanArgument = q11EdgeS001G015082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P07AtanArgument q11EdgeS001G015082P07AtanMagnitude q11EdgeS001G015082P07AtanPositive q11EdgeS001G015082P07AtanValue
    q11EdgeS001G015082P07AtanMagnitude_exact q11EdgeS001G015082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P07AtanArgument = N3.frac (799429064249770136227) (60962228831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60962228831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60962228831249999999 rfl
  have hInt7 : (0 : Int) * 60962228831250000000 ≤ (799429064249770136227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799429064249770136227 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P07AtanPositive.lo = N3.frac (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e06bbb3dd5cc5a1d
  have hBridge10 : q11EdgeS001G015082P07AtanPositive.hi = N3.frac (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8967ec51c364e9c1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1643425099425 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40497584639346073512886587242805984881257992126926531230538805195858718911471179768181191112315655530186495654229401796355449150076917634077892750491384978296052645888 rfl
  have hInt13 : (65681735654930046974774704780108281226920522817580564382187478834664071664339357033289917060286619591720482747230147458271791123369790911369155236647192306946173071063 : Int) * 1099511627776 < ((1643425099425 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3445903938461385881670927512204382694506258915680851735227046443617802955758927218793555266589030670093005630884273618746255245071063869553932555108615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P07AtanPositive.lo) = N3.frac (1643425099425) 1099511627776 := root129_rdn_cert (1643425099425 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1643425099427 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40519504486950867918502317767849223683897678511980979152016668765650820382092013198400659613464612157435305426698443113220256557472259566245112409386226466087675887615 rfl
  have hInt17 : (65681735654970033280798900084343474811820688120239865558057667352836037684947725726189384538793972794596933600255462895986519297922634860830670497780181855882789228841 : Int) * 1099511627776 ≤ (1643425099427 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3423984090856591476055196987161143891866572530626403813749182873825701485138093788574086765440074042844195858415232301881447837675721937386712896213773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G015082P07AtanPositive.hi) = N3.frac (1643425099427) 1099511627776 := root129_rup_cert (1643425099427 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P07AtanValue.lo = N3.frac (1643425099425) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G015082P07AtanValue.hi = N3.frac (1643425099427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643425099425 : Int) * 1099511627776 = (1643425099425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P07AtanPositive.lo) = q11EdgeS001G015082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643425099427 : Int) * 1099511627776 = (1643425099427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P07AtanPositive.hi) = q11EdgeS001G015082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P07 : EV := ⟨⟨((-896743799329 : Rat) / 1099511627776), ((-448371899663 : Rat) / 549755813888)⟩, ⟨((543670530895 : Rat) / 2199023255552), ((271835265449 : Rat) / 1099511627776)⟩, ⟨((1643425099425 : Rat) / 1099511627776), ((1643425099427 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G015082P07AtU_exact : edge q11EdgeS001G015082P07U q11EdgeS001G015082Y = q11EdgeS001G015082P07 := by
  refine q11Edge082_exact q11EdgeS001G015082P07U q11EdgeS001G015082Y q11EdgeS001G015082P07LogArgument q11EdgeS001G015082P07AtanArgument q11EdgeS001G015082P07LogValue q11EdgeS001G015082P07AtanValue q11EdgeS001G015082P07
    q11EdgeS001G015082P07LogArgument_exact q11EdgeS001G015082P07AtanArgument_exact q11EdgeS001G015082P07LogValue_exact q11EdgeS001G015082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P07U = N3.frac (799429064249770136227) (626133889390079880625) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (626133889390079880625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626133889390079880624 rfl
  have hInt18 : (0 : Int) * 626133889390079880625 ≤ (799429064249770136227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799429064249770136227 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P07LogValue.lo = N3.frac (543670530895) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G015082P07LogValue.hi = N3.frac (271835265449) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543670530895 : Int) * (2199023255552 : Int) = (543670530895 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.lo) = N3.frac (543670530895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271835265449 : Int) * (1099511627776 : Int) = (271835265449 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.hi) = N3.frac (271835265449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P07AtanValue.lo = N3.frac (1643425099425) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G015082P07AtanValue.hi = N3.frac (1643425099427) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543670530895 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655352724657 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1655352724657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626133889390079880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376882983858009330745323028480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799429064249770136227 : Int) * (-1655352724657 : Int) * (1376882983858009330745323028480000 : Int) = (-1323337079675852906589314511849139 : Int) * 626133889390079880625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1323337079675852906589314511849139) (1376882983858009330745323028480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (1643425099425 : Int) * (8605518649112558317158268928 : Int) = (1252335712227082909962890625 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P07AtanValue.lo) = N3.frac (1252335712227082909962890625) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376882983858009330745323028480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (18861410737780949736237301760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1323337079675852906589314511849139 : Int) * 8605518649112558317158268928 + (1252335712227082909962890625 : Int) * 1376882983858009330745323028480000) * (18861410737780949736237301760000 : Int) = (-15383059804376981383496602902043 : Int) * 1376882983858009330745323028480000 * 8605518649112558317158268928 := rfl
  have hBridge57 : ((q11EdgeS001G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P07AtanValue.lo)) = N3.frac (-15383059804376981383496602902043) (18861410737780949736237301760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271835265449 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827676362327 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827676362327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626133889390079880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688441491929004665372661514240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799429064249770136227 : Int) * (-827676362327 : Int) * (688441491929004665372661514240000 : Int) = (-661668539836727309698282600720229 : Int) * 626133889390079880625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.hi) - (1 : Rat))) = N3.frac (-661668539836727309698282600720229) (688441491929004665372661514240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (1643425099427 : Int) * (8605518649112558317158268928 : Int) = (1252335712228606965683671875 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P07AtanValue.hi) = N3.frac (1252335712228606965683671875) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688441491929004665372661514240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688441491929004665372661514240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-661668539836727309698282600720229 : Int) * 8605518649112558317158268928 + (1252335712228606965683671875 : Int) * 688441491929004665372661514240000) * (688441491929004665372661514240000 : Int) = (-561481682858438752443588850720229 : Int) * 688441491929004665372661514240000 * 8605518649112558317158268928 := rfl
  have hBridge77 : ((q11EdgeS001G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P07AtanValue.hi)) = N3.frac (-561481682858438752443588850720229) (688441491929004665372661514240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18861410737780949736237301760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-896743799329 : Int) * 18861410737780949736237301760000 ≤ (-15383059804376981383496602902043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16394898517820049602274113093632 rfl
  have hInt80 : (-15383059804376981383496602902043 : Int) * 1099511627776 < ((-896743799329 : Int)+1) * 18861410737780949736237301760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2466512219960900133963188666367 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P07AtanValue.lo))) = N3.frac (-896743799329) 1099511627776 := root129_rdn_cert (-896743799329 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688441491929004665372661514240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-896743799326 : Int)-1) * 688441491929004665372661514240000 < (-561481682858438752443588850720229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674060498539687726846455154999295 rfl
  have hInt84 : (-561481682858438752443588850720229 : Int) * 1099511627776 ≤ (-896743799326 : Int) * 688441491929004665372661514240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14380993389316938526206359240704 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P07AtanValue.hi))) = N3.frac (-896743799326) 1099511627776 := root129_rup_cert (-896743799326 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P07.g.lo = N3.frac (-896743799329) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-896743799329 : Int) * 1099511627776 = (-896743799329 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P07AtanValue.lo))) = q11EdgeS001G015082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P07.g.hi = N3.frac (-448371899663) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-896743799326 : Int) * 549755813888 = (-448371899663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P07AtanValue.hi))) = q11EdgeS001G015082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P07.l.lo = N3.frac (543670530895) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543670530895 : Int) * 2199023255552 = (543670530895 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.lo) = q11EdgeS001G015082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P07.l.hi = N3.frac (271835265449) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271835265449 : Int) * 1099511627776 = (271835265449 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P07LogValue.hi) = q11EdgeS001G015082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P07.a.lo = N3.frac (1643425099425) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643425099425 : Int) * 1099511627776 = (1643425099425 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G015082P07AtanValue.lo = q11EdgeS001G015082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P07.a.hi = N3.frac (1643425099427) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643425099427 : Int) * 1099511627776 = (1643425099427 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G015082P07AtanValue.hi = q11EdgeS001G015082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P07_exact : edge (q11EdgeS001G015082X - pinnedEdge 7) q11EdgeS001G015082Y = q11EdgeS001G015082P07 := by
  rw [q11EdgeS001G015082P07U_exact]
  exact q11EdgeS001G015082P07AtU_exact

end Li2Lean.P0.Q11Data
end
