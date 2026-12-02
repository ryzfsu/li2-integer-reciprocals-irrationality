/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082F03U : Rat := ((29916289680968659481301 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082F03LogArgument : Rat := ((897992408927562978926219319738074322368652601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082F03AtanArgument : Rat := ((29916289680968659481301 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082F03U_exact : q11EdgeS003G024082X + frequencyEdge 3 = q11EdgeS003G024082F03U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 2 + (7 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (29916289680968659481301 : Int) * 5114720186568947245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G024082X + frequencyEdge 3) = N3.frac (29916289680968659481301) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082F03U = N3.frac (29916289680968659481301) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29916289680968659481301 : Int) * 5114720186568947245000 = (29916289680968659481301 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X + frequencyEdge 3) = q11EdgeS003G024082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082F03LogArgument_exact : q11EdgeS003G024082F03U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082F03LogArgument := by
  have hBridge1 : q11EdgeS003G024082F03U = N3.frac (29916289680968659481301) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29916289680968659481301 : Int) * (29916289680968659481301 : Int) * (26160362586895886513864876107593090025000000 : Int) = (894984388275631897688696819738074322368652601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082F03U * q11EdgeS003G024082F03U) = N3.frac (894984388275631897688696819738074322368652601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03U ^ 2) = (q11EdgeS003G024082F03U * q11EdgeS003G024082F03U) := pow_two q11EdgeS003G024082F03U
  have hBridge8 : (q11EdgeS003G024082F03U ^ 2) = N3.frac (894984388275631897688696819738074322368652601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((894984388275631897688696819738074322368652601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (897992408927562978926219319738074322368652601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082F03U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (897992408927562978926219319738074322368652601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082F03LogArgument = N3.frac (897992408927562978926219319738074322368652601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (897992408927562978926219319738074322368652601 : Int) * 26160362586895886513864876107593090025000000 = (897992408927562978926219319738074322368652601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082F03U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082F03AtanArgument_exact : q11EdgeS003G024082F03U / q11EdgeS003G024082Y = q11EdgeS003G024082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G024082F03U = N3.frac (29916289680968659481301) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29916289680968659481301 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (29916289680968659481301 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082F03U / q11EdgeS003G024082Y) = N3.frac (29916289680968659481301) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082F03AtanArgument = N3.frac (29916289680968659481301) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29916289680968659481301 : Int) * 1734364624850000000000 = (29916289680968659481301 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082F03U / q11EdgeS003G024082Y) = q11EdgeS003G024082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082F03LogK : Int := 5
def q11EdgeS003G024082F03LogDown : Rat := ((1179447881301 : Rat) / 1099511627776)
def q11EdgeS003G024082F03LogUp : Rat := ((589723940651 : Rat) / 549755813888)
def q11EdgeS003G024082F03LogY : Rat := ((79936253525 : Rat) / 2278959509077)
theorem q11EdgeS003G024082F03LogK_exact : logRed q11EdgeS003G024082F03LogArgument = q11EdgeS003G024082F03LogK := by
  have hBridge1 : q11EdgeS003G024082F03LogArgument = N3.frac (897992408927562978926219319738074322368652601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10290582767451980148351530816545021717107401 : Int) * 897992408927562978926219319738074322368652601 + (-353239186877385165794388238747085803384703263 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082F03LogArgument.num = (897992408927562978926219319738074322368652601 : Int) ∧ q11EdgeS003G024082F03LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (10290582767451980148351530816545021717107401) (-353239186877385165794388238747085803384703263) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 897992408927562978926219319738074322368652601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (897992408927562978926219319738074322368652601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 897992408927562978926219319738074322368652601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (837131602780668368443676035442978880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (897992408927562978926219319738074322368652601 : Int) * 1 * (837131602780668368443676035442978880800000000 : Int) = (897992408927562978926219319738074322368652601 : Int) * 26160362586895886513864876107593090025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082F03LogArgument / pow2z (5 : Int)) = N3.frac (897992408927562978926219319738074322368652601) (837131602780668368443676035442978880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (837131602780668368443676035442978880800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837131602780668368443676035442978880799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (897992408927562978926219319738074322368652601 : Int) * 3 ≤ (4 : Int) * 837131602780668368443676035442978880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654549184339984536996046182557692556094042197 rfl
  have hBridge42 : (q11EdgeS003G024082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (837131602780668368443676035442978880800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837131602780668368443676035442978880799999999 rfl
  have hInt45 : (2 : Int) * 837131602780668368443676035442978880800000000 ≤ (897992408927562978926219319738074322368652601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019714021221352199891305888328265205505957803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G024082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 897992408927562978926219319738074322368652601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G024082F03LogDown_exact : rdn (q11EdgeS003G024082F03LogArgument / pow2z q11EdgeS003G024082F03LogK) = q11EdgeS003G024082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogArgument = N3.frac (897992408927562978926219319738074322368652601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (837131602780668368443676035442978880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897992408927562978926219319738074322368652601 : Int) * 1 * (837131602780668368443676035442978880800000000 : Int) = (897992408927562978926219319738074322368652601 : Int) * 26160362586895886513864876107593090025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F03LogArgument / pow2z q11EdgeS003G024082F03LogK) = N3.frac (897992408927562978926219319738074322368652601) (837131602780668368443676035442978880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (837131602780668368443676035442978880800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1179447881301 : Int) * 837131602780668368443676035442978880800000000 ≤ (897992408927562978926219319738074322368652601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666578070320842095540680195577161360566245376 rfl
  have hInt18 : (897992408927562978926219319738074322368652601 : Int) * 1099511627776 < ((1179447881301 : Int)+1) * 837131602780668368443676035442978880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170553532459826272902995839865817520233754623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082F03LogArgument / pow2z q11EdgeS003G024082F03LogK)) = N3.frac (1179447881301) 1099511627776 := root129_rdn_cert (1179447881301 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F03LogDown = N3.frac (1179447881301) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1179447881301 : Int) * 1099511627776 = (1179447881301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082F03LogArgument / pow2z q11EdgeS003G024082F03LogK)) = q11EdgeS003G024082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F03LogUp_exact : rup (q11EdgeS003G024082F03LogArgument / pow2z q11EdgeS003G024082F03LogK) = q11EdgeS003G024082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogArgument = N3.frac (897992408927562978926219319738074322368652601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (837131602780668368443676035442978880800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897992408927562978926219319738074322368652601 : Int) * 1 * (837131602780668368443676035442978880800000000 : Int) = (897992408927562978926219319738074322368652601 : Int) * 26160362586895886513864876107593090025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F03LogArgument / pow2z q11EdgeS003G024082F03LogK) = N3.frac (897992408927562978926219319738074322368652601) (837131602780668368443676035442978880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (837131602780668368443676035442978880800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1179447881302 : Int)-1) * 837131602780668368443676035442978880800000000 < (897992408927562978926219319738074322368652601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666578070320842095540680195577161360566245375 rfl
  have hInt18 : (897992408927562978926219319738074322368652601 : Int) * 1099511627776 ≤ (1179447881302 : Int) * 837131602780668368443676035442978880800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170553532459826272902995839865817520233754624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082F03LogArgument / pow2z q11EdgeS003G024082F03LogK)) = N3.frac (1179447881302) 1099511627776 := root129_rup_cert (1179447881302 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F03LogUp = N3.frac (589723940651) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1179447881302 : Int) * 549755813888 = (589723940651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082F03LogArgument / pow2z q11EdgeS003G024082F03LogK)) = q11EdgeS003G024082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F03LogY_exact : logCoordinate q11EdgeS003G024082F03LogDown = q11EdgeS003G024082F03LogY := by
  have hBridge1 : q11EdgeS003G024082F03LogDown = N3.frac (1179447881301) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1179447881301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (79936253525 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082F03LogDown - (1 : Rat)) = N3.frac (79936253525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1179447881301 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2278959509077 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082F03LogDown + (1 : Rat)) = N3.frac (2278959509077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79936253525 : Int) * 1099511627776 * (2278959509077 : Int) = (79936253525 : Int) * 1099511627776 * (2278959509077 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082F03LogDown - (1 : Rat)) / (q11EdgeS003G024082F03LogDown + (1 : Rat))) = N3.frac (79936253525) (2278959509077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082F03LogDown = ((q11EdgeS003G024082F03LogDown - (1 : Rat)) / (q11EdgeS003G024082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082F03LogDown = N3.frac (79936253525) (2278959509077) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt23 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79936253525 : Int) * 2278959509077 = (79936253525 : Int) * 2278959509077 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082F03LogDown = q11EdgeS003G024082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082F03LogH0 : Rat := ((2619856629069388608097242131762014877970039388492539984672402262567888352022768432459001340128395571026413449150078385553359132 : Rat) / 2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757)
def q11EdgeS003G024082F03LogH1 : Rat := ((168199850519756428460119450123753286598099981972319506201452660771426472879508929108987647308971774311 : Rat) / 504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933)
def q11EdgeS003G024082F03LogH2 : Rat := ((97170567937050266975890716696438576028859389563166186369002806303571283027552 : Rat) / 485425842494612267536861817131718264950948652331317064754909622563522923278385)
def q11EdgeS003G024082F03LogH3 : Rat := ((2672990587498278794877435568265866682174928030730559 : Rat) / 18693028610093630734459662572077175920100057510341413)
def q11EdgeS003G024082F03LogH4 : Rat := ((57187729125785806973641844 : Rat) / 514171987957235603693800971)
def q11EdgeS003G024082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F03LogP1 : Rat := ((6389804627613074925625 : Rat) / 5193656444012480845391929)
def q11EdgeS003G024082F03LogP2 : Rat := ((40829603179065467122288472598180099281640625 : Rat) / 26974067258432367582192875284382649235353618341041)
def q11EdgeS003G024082F03LogP3 : Rat := ((260893187337198037286219081849616798287070756653618817099853515625 : Rat) / 140094038237983338394476714900928792193635974698792803681070598142430858089)
def q11EdgeS003G024082F03LogP4 : Rat := ((1667056495759952899289623091043517876314060001186281085333440545343434969165191650390625 : Rat) / 727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681)
def q11EdgeS003G024082F03LogP5 : Rat := ((10652165311099383454333604891821401576304581626395324652355266922626027410707129768810756021823978424072265625 : Rat) / 3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649)
def q11EdgeS003G024082F03LogP6 : Rat := ((68065255198962310309195571237599156652887651179816219937735906228106275189231221523144894027289848006464887522177755832672119140625 : Rat) / 19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921)
theorem q11EdgeS003G024082F03LogH6_exact : hsum (q11EdgeS003G024082F03LogY ^ 2) 6 0 = q11EdgeS003G024082F03LogH6 := by
  have hBridge1 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt2 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge6 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge8 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082F03LogH5_exact : hsum (q11EdgeS003G024082F03LogY ^ 2) 5 1 = q11EdgeS003G024082F03LogH5 := by
  have hBridge1 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt2 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge6 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge8 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6389804627613074925625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5193656444012480845391929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH6)) = q11EdgeS003G024082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 5 0 q11EdgeS003G024082F03LogH6 q11EdgeS003G024082F03LogH5 q11EdgeS003G024082F03LogH6_exact hBridge32
theorem q11EdgeS003G024082F03LogH4_exact : hsum (q11EdgeS003G024082F03LogY ^ 2) 4 2 = q11EdgeS003G024082F03LogH4 := by
  have hBridge1 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt2 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge6 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge8 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogH4 = N3.frac (57187729125785806973641844) (514171987957235603693800971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57130220884137289299311219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6389804627613074925625 : Int) * (1 : Int) * (57130220884137289299311219 : Int) = (6389804627613074925625 : Int) * 5193656444012480845391929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH5) = N3.frac (6389804627613074925625) (57130220884137289299311219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57130220884137289299311219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (514171987957235603693800971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57130220884137289299311219 + (6389804627613074925625 : Int) * 9) * (514171987957235603693800971 : Int) = (57187729125785806973641844 : Int) * 9 * 57130220884137289299311219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH5)) = N3.frac (57187729125785806973641844) (514171987957235603693800971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (514171987957235603693800971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (514171987957235603693800971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57187729125785806973641844 : Int) * 514171987957235603693800971 = (57187729125785806973641844 : Int) * 514171987957235603693800971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH5)) = q11EdgeS003G024082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 4 1 q11EdgeS003G024082F03LogH5 q11EdgeS003G024082F03LogH4 q11EdgeS003G024082F03LogH5_exact hBridge32
theorem q11EdgeS003G024082F03LogH3_exact : hsum (q11EdgeS003G024082F03LogY ^ 2) 3 3 = q11EdgeS003G024082F03LogH3 := by
  have hBridge1 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt2 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge6 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge8 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogH3 = N3.frac (2672990587498278794877435568265866682174928030730559) (18693028610093630734459662572077175920100057510341413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F03LogH4 = N3.frac (57187729125785806973641844) (514171987957235603693800971) := rfl
  have hInt19 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (514171987957235603693800971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2670432658584804390637094653153882274300008215763059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6389804627613074925625 : Int) * (57187729125785806973641844 : Int) * (2670432658584804390637094653153882274300008215763059 : Int) = (365418416210629177191559301712058267845687852500 : Int) * 5193656444012480845391929 * 514171987957235603693800971 := rfl
  have hBridge23 : ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH4) = N3.frac (365418416210629177191559301712058267845687852500) (2670432658584804390637094653153882274300008215763059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2670432658584804390637094653153882274300008215763059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18693028610093630734459662572077175920100057510341413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2670432658584804390637094653153882274300008215763059 + (365418416210629177191559301712058267845687852500 : Int) * 7) * (18693028610093630734459662572077175920100057510341413 : Int) = (2672990587498278794877435568265866682174928030730559 : Int) * 7 * 2670432658584804390637094653153882274300008215763059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH4)) = N3.frac (2672990587498278794877435568265866682174928030730559) (18693028610093630734459662572077175920100057510341413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18693028610093630734459662572077175920100057510341413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18693028610093630734459662572077175920100057510341413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2672990587498278794877435568265866682174928030730559 : Int) * 18693028610093630734459662572077175920100057510341413 = (2672990587498278794877435568265866682174928030730559 : Int) * 18693028610093630734459662572077175920100057510341413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH4)) = q11EdgeS003G024082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 3 2 q11EdgeS003G024082F03LogH4 q11EdgeS003G024082F03LogH3 q11EdgeS003G024082F03LogH4_exact hBridge32
theorem q11EdgeS003G024082F03LogH2_exact : hsum (q11EdgeS003G024082F03LogY ^ 2) 2 4 = q11EdgeS003G024082F03LogH2 := by
  have hBridge1 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt2 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge6 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge8 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogH2 = N3.frac (97170567937050266975890716696438576028859389563166186369002806303571283027552) (485425842494612267536861817131718264950948652331317064754909622563522923278385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F03LogH3 = N3.frac (2672990587498278794877435568265866682174928030730559) (18693028610093630734459662572077175920100057510341413) := rfl
  have hInt19 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18693028610093630734459662572077175920100057510341413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97085168498922453507372363426343652990189730466263412950981924512704584655677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6389804627613074925625 : Int) * (2672990587498278794877435568265866682174928030730559 : Int) * (97085168498922453507372363426343652990189730466263412950981924512704584655677 : Int) = (17079887625562693703670654018984607733931819380554683604176358173339674375 : Int) * 5193656444012480845391929 * 18693028610093630734459662572077175920100057510341413 := rfl
  have hBridge23 : ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH3) = N3.frac (17079887625562693703670654018984607733931819380554683604176358173339674375) (97085168498922453507372363426343652990189730466263412950981924512704584655677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97085168498922453507372363426343652990189730466263412950981924512704584655677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (485425842494612267536861817131718264950948652331317064754909622563522923278385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97085168498922453507372363426343652990189730466263412950981924512704584655677 + (17079887625562693703670654018984607733931819380554683604176358173339674375 : Int) * 5) * (485425842494612267536861817131718264950948652331317064754909622563522923278385 : Int) = (97170567937050266975890716696438576028859389563166186369002806303571283027552 : Int) * 5 * 97085168498922453507372363426343652990189730466263412950981924512704584655677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH3)) = N3.frac (97170567937050266975890716696438576028859389563166186369002806303571283027552) (485425842494612267536861817131718264950948652331317064754909622563522923278385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (485425842494612267536861817131718264950948652331317064754909622563522923278385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485425842494612267536861817131718264950948652331317064754909622563522923278385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97170567937050266975890716696438576028859389563166186369002806303571283027552 : Int) * 485425842494612267536861817131718264950948652331317064754909622563522923278385 = (97170567937050266975890716696438576028859389563166186369002806303571283027552 : Int) * 485425842494612267536861817131718264950948652331317064754909622563522923278385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH3)) = q11EdgeS003G024082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 2 3 q11EdgeS003G024082F03LogH3 q11EdgeS003G024082F03LogH2 q11EdgeS003G024082F03LogH3_exact hBridge32
theorem q11EdgeS003G024082F03LogH1_exact : hsum (q11EdgeS003G024082F03LogY ^ 2) 1 5 = q11EdgeS003G024082F03LogH1 := by
  have hBridge1 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt2 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge6 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge8 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogH1 = N3.frac (168199850519756428460119450123753286598099981972319506201452660771426472879508929108987647308971774311) (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F03LogH2 = N3.frac (97170567937050266975890716696438576028859389563166186369002806303571283027552) (485425842494612267536861817131718264950948652331317064754909622563522923278385) := rfl
  have hInt19 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485425842494612267536861817131718264950948652331317064754909622563522923278385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6389804627613074925625 : Int) * (97170567937050266975890716696438576028859389563166186369002806303571283027552 : Int) * (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 : Int) = (124180188934390895873015580220275992467458807732877736908123894408447167038751316719421253445164000 : Int) * 5193656444012480845391929 * 485425842494612267536861817131718264950948652331317064754909622563522923278385 := rfl
  have hBridge23 : ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH2) = N3.frac (124180188934390895873015580220275992467458807732877736908123894408447167038751316719421253445164000) (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 + (124180188934390895873015580220275992467458807732877736908123894408447167038751316719421253445164000 : Int) * 3) * (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 : Int) = (168199850519756428460119450123753286598099981972319506201452660771426472879508929108987647308971774311 : Int) * 3 * 504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH2)) = N3.frac (168199850519756428460119450123753286598099981972319506201452660771426472879508929108987647308971774311) (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168199850519756428460119450123753286598099981972319506201452660771426472879508929108987647308971774311 : Int) * 504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 = (168199850519756428460119450123753286598099981972319506201452660771426472879508929108987647308971774311 : Int) * 504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH2)) = q11EdgeS003G024082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 1 4 q11EdgeS003G024082F03LogH2 q11EdgeS003G024082F03LogH1 q11EdgeS003G024082F03LogH2_exact hBridge32
theorem q11EdgeS003G024082F03LogH0_exact : hsum (q11EdgeS003G024082F03LogY ^ 2) 0 6 = q11EdgeS003G024082F03LogH0 := by
  have hBridge1 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt2 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge6 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge8 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F03LogH0 = N3.frac (2619856629069388608097242131762014877970039388492539984672402262567888352022768432459001340128395571026413449150078385553359132) (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F03LogH1 = N3.frac (168199850519756428460119450123753286598099981972319506201452660771426472879508929108987647308971774311) (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933) := rfl
  have hInt19 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6389804627613074925625 : Int) * (168199850519756428460119450123753286598099981972319506201452660771426472879508929108987647308971774311 : Int) * (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 : Int) = (1074764183214967092335001537344757838474232297442323222362391027991914582065176808694185272360727941497819138927940610619375 : Int) * 5193656444012480845391929 * 504227010992466112692739303630599031816897569493759885393633610631054077137410533376804678166579830933 := rfl
  have hBridge23 : ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH1) = N3.frac (1074764183214967092335001537344757838474232297442323222362391027991914582065176808694185272360727941497819138927940610619375) (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 + (1074764183214967092335001537344757838474232297442323222362391027991914582065176808694185272360727941497819138927940610619375 : Int) * 1) * (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 : Int) = (2619856629069388608097242131762014877970039388492539984672402262567888352022768432459001340128395571026413449150078385553359132 : Int) * 1 * 2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH1)) = N3.frac (2619856629069388608097242131762014877970039388492539984672402262567888352022768432459001340128395571026413449150078385553359132) (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2619856629069388608097242131762014877970039388492539984672402262567888352022768432459001340128395571026413449150078385553359132 : Int) * 2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 = (2619856629069388608097242131762014877970039388492539984672402262567888352022768432459001340128395571026413449150078385553359132 : Int) * 2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F03LogY ^ 2) * q11EdgeS003G024082F03LogH1)) = q11EdgeS003G024082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 0 5 q11EdgeS003G024082F03LogH1 q11EdgeS003G024082F03LogH0 q11EdgeS003G024082F03LogH1_exact hBridge32
theorem q11EdgeS003G024082F03LogP0_exact : (q11EdgeS003G024082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F03LogP0 := by
  have hBridge1 : q11EdgeS003G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082F03LogP1_exact : (q11EdgeS003G024082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F03LogP1 := by
  have hBridge1 : q11EdgeS003G024082F03LogP1 = N3.frac (6389804627613074925625) (5193656444012480845391929) := rfl
  have hBridge2 : q11EdgeS003G024082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt4 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge8 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge10 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6389804627613074925625 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 1 * 5193656444012480845391929 := rfl
  have hBridge15 : (q11EdgeS003G024082F03LogP0 * (q11EdgeS003G024082F03LogY ^ 2)) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6389804627613074925625 : Int) * 5193656444012480845391929 = (6389804627613074925625 : Int) * 5193656444012480845391929 := rfl
  have hBridge19 : (q11EdgeS003G024082F03LogP0 * (q11EdgeS003G024082F03LogY ^ 2)) = q11EdgeS003G024082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 0 q11EdgeS003G024082F03LogP0 q11EdgeS003G024082F03LogP1 q11EdgeS003G024082F03LogP0_exact hBridge19
theorem q11EdgeS003G024082F03LogP2_exact : (q11EdgeS003G024082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F03LogP2 := by
  have hBridge1 : q11EdgeS003G024082F03LogP2 = N3.frac (40829603179065467122288472598180099281640625) (26974067258432367582192875284382649235353618341041) := rfl
  have hBridge2 : q11EdgeS003G024082F03LogP1 = N3.frac (6389804627613074925625) (5193656444012480845391929) := rfl
  have hBridge3 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt4 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge8 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge10 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge9.trans hBridge8
  have hInt11 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26974067258432367582192875284382649235353618341041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6389804627613074925625 : Int) * (6389804627613074925625 : Int) * (26974067258432367582192875284382649235353618341041 : Int) = (40829603179065467122288472598180099281640625 : Int) * 5193656444012480845391929 * 5193656444012480845391929 := rfl
  have hBridge15 : (q11EdgeS003G024082F03LogP1 * (q11EdgeS003G024082F03LogY ^ 2)) = N3.frac (40829603179065467122288472598180099281640625) (26974067258432367582192875284382649235353618341041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26974067258432367582192875284382649235353618341041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26974067258432367582192875284382649235353618341041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40829603179065467122288472598180099281640625 : Int) * 26974067258432367582192875284382649235353618341041 = (40829603179065467122288472598180099281640625 : Int) * 26974067258432367582192875284382649235353618341041 := rfl
  have hBridge19 : (q11EdgeS003G024082F03LogP1 * (q11EdgeS003G024082F03LogY ^ 2)) = q11EdgeS003G024082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 1 q11EdgeS003G024082F03LogP1 q11EdgeS003G024082F03LogP2 q11EdgeS003G024082F03LogP1_exact hBridge19
theorem q11EdgeS003G024082F03LogP3_exact : (q11EdgeS003G024082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F03LogP3 := by
  have hBridge1 : q11EdgeS003G024082F03LogP3 = N3.frac (260893187337198037286219081849616798287070756653618817099853515625) (140094038237983338394476714900928792193635974698792803681070598142430858089) := rfl
  have hBridge2 : q11EdgeS003G024082F03LogP2 = N3.frac (40829603179065467122288472598180099281640625) (26974067258432367582192875284382649235353618341041) := rfl
  have hBridge3 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt4 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge8 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge10 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge9.trans hBridge8
  have hInt11 : (26974067258432367582192875284382649235353618341041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (140094038237983338394476714900928792193635974698792803681070598142430858089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40829603179065467122288472598180099281640625 : Int) * (6389804627613074925625 : Int) * (140094038237983338394476714900928792193635974698792803681070598142430858089 : Int) = (260893187337198037286219081849616798287070756653618817099853515625 : Int) * 26974067258432367582192875284382649235353618341041 * 5193656444012480845391929 := rfl
  have hBridge15 : (q11EdgeS003G024082F03LogP2 * (q11EdgeS003G024082F03LogY ^ 2)) = N3.frac (260893187337198037286219081849616798287070756653618817099853515625) (140094038237983338394476714900928792193635974698792803681070598142430858089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140094038237983338394476714900928792193635974698792803681070598142430858089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (140094038237983338394476714900928792193635974698792803681070598142430858089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260893187337198037286219081849616798287070756653618817099853515625 : Int) * 140094038237983338394476714900928792193635974698792803681070598142430858089 = (260893187337198037286219081849616798287070756653618817099853515625 : Int) * 140094038237983338394476714900928792193635974698792803681070598142430858089 := rfl
  have hBridge19 : (q11EdgeS003G024082F03LogP2 * (q11EdgeS003G024082F03LogY ^ 2)) = q11EdgeS003G024082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 2 q11EdgeS003G024082F03LogP2 q11EdgeS003G024082F03LogP3 q11EdgeS003G024082F03LogP2_exact hBridge19
theorem q11EdgeS003G024082F03LogP4_exact : (q11EdgeS003G024082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F03LogP4 := by
  have hBridge1 : q11EdgeS003G024082F03LogP4 = N3.frac (1667056495759952899289623091043517876314060001186281085333440545343434969165191650390625) (727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681) := rfl
  have hBridge2 : q11EdgeS003G024082F03LogP3 = N3.frac (260893187337198037286219081849616798287070756653618817099853515625) (140094038237983338394476714900928792193635974698792803681070598142430858089) := rfl
  have hBridge3 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt4 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge8 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge10 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge9.trans hBridge8
  have hInt11 : (140094038237983338394476714900928792193635974698792803681070598142430858089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (260893187337198037286219081849616798287070756653618817099853515625 : Int) * (6389804627613074925625 : Int) * (727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681 : Int) = (1667056495759952899289623091043517876314060001186281085333440545343434969165191650390625 : Int) * 140094038237983338394476714900928792193635974698792803681070598142430858089 * 5193656444012480845391929 := rfl
  have hBridge15 : (q11EdgeS003G024082F03LogP3 * (q11EdgeS003G024082F03LogY ^ 2)) = N3.frac (1667056495759952899289623091043517876314060001186281085333440545343434969165191650390625) (727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1667056495759952899289623091043517876314060001186281085333440545343434969165191650390625 : Int) * 727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681 = (1667056495759952899289623091043517876314060001186281085333440545343434969165191650390625 : Int) * 727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681 := rfl
  have hBridge19 : (q11EdgeS003G024082F03LogP3 * (q11EdgeS003G024082F03LogY ^ 2)) = q11EdgeS003G024082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 3 q11EdgeS003G024082F03LogP3 q11EdgeS003G024082F03LogP4 q11EdgeS003G024082F03LogP3_exact hBridge19
theorem q11EdgeS003G024082F03LogP5_exact : (q11EdgeS003G024082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F03LogP5 := by
  have hBridge1 : q11EdgeS003G024082F03LogP5 = N3.frac (10652165311099383454333604891821401576304581626395324652355266922626027410707129768810756021823978424072265625) (3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649) := rfl
  have hBridge2 : q11EdgeS003G024082F03LogP4 = N3.frac (1667056495759952899289623091043517876314060001186281085333440545343434969165191650390625) (727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681) := rfl
  have hBridge3 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt4 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge8 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge10 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge9.trans hBridge8
  have hInt11 : (727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1667056495759952899289623091043517876314060001186281085333440545343434969165191650390625 : Int) * (6389804627613074925625 : Int) * (3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649 : Int) = (10652165311099383454333604891821401576304581626395324652355266922626027410707129768810756021823978424072265625 : Int) * 727600304462433063048685863824818227730010922790418305041318341458952492261775661438390588984963681 * 5193656444012480845391929 := rfl
  have hBridge15 : (q11EdgeS003G024082F03LogP4 * (q11EdgeS003G024082F03LogY ^ 2)) = N3.frac (10652165311099383454333604891821401576304581626395324652355266922626027410707129768810756021823978424072265625) (3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10652165311099383454333604891821401576304581626395324652355266922626027410707129768810756021823978424072265625 : Int) * 3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649 = (10652165311099383454333604891821401576304581626395324652355266922626027410707129768810756021823978424072265625 : Int) * 3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649 := rfl
  have hBridge19 : (q11EdgeS003G024082F03LogP4 * (q11EdgeS003G024082F03LogY ^ 2)) = q11EdgeS003G024082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 4 q11EdgeS003G024082F03LogP4 q11EdgeS003G024082F03LogP5 q11EdgeS003G024082F03LogP4_exact hBridge19
theorem q11EdgeS003G024082F03LogP6_exact : (q11EdgeS003G024082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F03LogP6 := by
  have hBridge1 : q11EdgeS003G024082F03LogP6 = N3.frac (68065255198962310309195571237599156652887651179816219937735906228106275189231221523144894027289848006464887522177755832672119140625) (19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921) := rfl
  have hBridge2 : q11EdgeS003G024082F03LogP5 = N3.frac (10652165311099383454333604891821401576304581626395324652355266922626027410707129768810756021823978424072265625) (3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649) := rfl
  have hBridge3 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hInt4 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge8 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge10 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge9.trans hBridge8
  have hInt11 : (3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10652165311099383454333604891821401576304581626395324652355266922626027410707129768810756021823978424072265625 : Int) * (6389804627613074925625 : Int) * (19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921 : Int) = (68065255198962310309195571237599156652887651179816219937735906228106275189231221523144894027289848006464887522177755832672119140625 : Int) * 3778906009936758500728581717495916479266327786717312642785050319682390241617176415079808304265562544134077388183478275530649 * 5193656444012480845391929 := rfl
  have hBridge15 : (q11EdgeS003G024082F03LogP5 * (q11EdgeS003G024082F03LogY ^ 2)) = N3.frac (68065255198962310309195571237599156652887651179816219937735906228106275189231221523144894027289848006464887522177755832672119140625) (19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68065255198962310309195571237599156652887651179816219937735906228106275189231221523144894027289848006464887522177755832672119140625 : Int) * 19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921 = (68065255198962310309195571237599156652887651179816219937735906228106275189231221523144894027289848006464887522177755832672119140625 : Int) * 19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921 := rfl
  have hBridge19 : (q11EdgeS003G024082F03LogP5 * (q11EdgeS003G024082F03LogY ^ 2)) = q11EdgeS003G024082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03LogY ^ 2) 5 q11EdgeS003G024082F03LogP5 q11EdgeS003G024082F03LogP6 q11EdgeS003G024082F03LogP5_exact hBridge19
def q11EdgeS003G024082F03LogPositive : QI := ⟨((3887781007645 : Rat) / 1099511627776), ((3887781007647 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082F03LogPositive_exact : logPos q11EdgeS003G024082F03LogArgument q11EdgeS003G024082F03LogK = q11EdgeS003G024082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082F03LogArgument q11EdgeS003G024082F03LogK q11EdgeS003G024082F03LogDown q11EdgeS003G024082F03LogUp q11EdgeS003G024082F03LogY q11EdgeS003G024082F03LogH0 q11EdgeS003G024082F03LogP6 q11EdgeS003G024082F03LogPositive
    q11EdgeS003G024082F03LogDown_exact q11EdgeS003G024082F03LogUp_exact q11EdgeS003G024082F03LogY_exact q11EdgeS003G024082F03LogH0_exact q11EdgeS003G024082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F03LogDown = N3.frac (1179447881301) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082F03LogUp = N3.frac (589723940651) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G024082F03LogY = N3.frac (79936253525) (2278959509077) := rfl
  have hBridge7 : q11EdgeS003G024082F03LogH0 = N3.frac (2619856629069388608097242131762014877970039388492539984672402262567888352022768432459001340128395571026413449150078385553359132) (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757) := rfl
  have hBridge8 : q11EdgeS003G024082F03LogP6 = N3.frac (68065255198962310309195571237599156652887651179816219937735906228106275189231221523144894027289848006464887522177755832672119140625) (19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1179447881301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179447881300 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2278959509077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2278959509076 rfl
  have hInt15 : (0 : Int) * 2278959509077 ≤ (79936253525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79936253525 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G024082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79936253525 : Int) * (2619856629069388608097242131762014877970039388492539984672402262567888352022768432459001340128395571026413449150078385553359132 : Int) * (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 : Int) = (209421523700442532593608014897839876250235005912775643785972761331410340831186463989409570292818184417054529942730361601216012990925940300 : Int) * 2278959509077 * 2618781864886173641004907130224670120131565156195097661450039871539896437440703255650307154856034843084915630011150444942739757 := rfl
  have hBridge21 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0) = N3.frac (209421523700442532593608014897839876250235005912775643785972761331410340831186463989409570292818184417054529942730361601216012990925940300) (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (209421523700442532593608014897839876250235005912775643785972761331410340831186463989409570292818184417054529942730361601216012990925940300 : Int) * (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 : Int) = (418843047400885065187216029795679752500470011825551287571945522662820681662372927978819140585636368834109059885460723202432025981851880600 : Int) * 1 * 5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) = N3.frac (418843047400885065187216029795679752500470011825551287571945522662820681662372927978819140585636368834109059885460723202432025981851880600) (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (44727633145448916717812084866055552479726071383310817147612334397657392991471970204693445574240520929003126691745552639836560154661287578144122624127628755146917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79936253525 : Int) * (68065255198962310309195571237599156652887651179816219937735906228106275189231221523144894027289848006464887522177755832672119140625 : Int) * (44727633145448916717812084866055552479726071383310817147612334397657392991471970204693445574240520929003126691745552639836560154661287578144122624127628755146917 : Int) = (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125 : Int) * 2278959509077 * 19626339549825537761441429128271783804145308327367754214190831120714176319829023617842001226914596679888050940967452141503610338943283779968856731921 := rfl
  have hBridge31 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) = N3.frac (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125) (44727633145448916717812084866055552479726071383310817147612334397657392991471970204693445574240520929003126691745552639836560154661287578144122624127628755146917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2278959509077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (79936253525 : Int) * (79936253525 : Int) * (5193656444012480845391929 : Int) = (6389804627613074925625 : Int) * 2278959509077 * 2278959509077 := rfl
  have hBridge36 : (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) = N3.frac (6389804627613074925625) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G024082F03LogY ^ 2) = (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogY) := pow_two q11EdgeS003G024082F03LogY
  have hBridge38 : (q11EdgeS003G024082F03LogY ^ 2) = N3.frac (6389804627613074925625) (5193656444012480845391929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5193656444012480845391929 - (6389804627613074925625 : Int) * 1) * (5193656444012480845391929 : Int) = (5187266639384867770466304 : Int) * 1 * 5193656444012480845391929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2)) = N3.frac (5187266639384867770466304) (5193656444012480845391929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (44727633145448916717812084866055552479726071383310817147612334397657392991471970204693445574240520929003126691745552639836560154661287578144122624127628755146917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5193656444012480845391929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (44672604315503020774741694857664348139476093931354332953984092221673375227183093259071460901563736393675927545079116437691283218763346364741065969831454852513792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5187266639384867770466304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125 : Int) * 5193656444012480845391929 * (44672604315503020774741694857664348139476093931354332953984092221673375227183093259071460901563736393675927545079116437691283218763346364741065969831454852513792 : Int) = (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125 : Int) * 44727633145448916717812084866055552479726071383310817147612334397657392991471970204693445574240520929003126691745552639836560154661287578144122624127628755146917 * (5187266639384867770466304 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))) = N3.frac (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125) (44672604315503020774741694857664348139476093931354332953984092221673375227183093259071460901563736393675927545079116437691283218763346364741065969831454852513792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44672604315503020774741694857664348139476093931354332953984092221673375227183093259071460901563736393675927545079116437691283218763346364741065969831454852513792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125 : Int) * (22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896 : Int) = (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125 : Int) * 1 * 44672604315503020774741694857664348139476093931354332953984092221673375227183093259071460901563736393675927545079116437691283218763346364741065969831454852513792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2)))) = N3.frac (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125) (22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G024082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G024082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G024082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G024082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((589723940651 : Int) * 1099511627776 - (1179447881301 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G024082F03LogUp - q11EdgeS003G024082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1179447881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179447881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1179447881301 : Int) = (1 : Int) * 1099511627776 * (1179447881301 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G024082F03LogUp - q11EdgeS003G024082F03LogDown) / q11EdgeS003G024082F03LogDown) = N3.frac (1) (1179447881301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((418843047400885065187216029795679752500470011825551287571945522662820681662372927978819140585636368834109059885460723202432025981851880600 : Int) * 22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896 - (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125 : Int) * 5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289) * (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) = (120702809273383663333689742603754312458087209802153289519669783340975476743500842916945298183146867289940382563471978728904532617676231153930196286677700854126175 : Int) * 5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 * 22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) = N3.frac (120702809273383663333689742603754312458087209802153289519669783340975476743500842916945298183146867289940382563471978728904532617676231153930196286677700854126175) (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G024082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((120702809273383663333689742603754312458087209802153289519669783340975476743500842916945298183146867289940382563471978728904532617676231153930196286677700854126175 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992) * (164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 : Int) = (579968031140696459387151228606475418736545082829034111704472138087204137910192754561123226048031630803548983763828957992854347054228132653994152200481090007420155720477801525807 : Int) * 1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) + ((q11EdgeS003G024082F03LogK : Rat) * L2.lo)) = N3.frac (579968031140696459387151228606475418736545082829034111704472138087204137910192754561123226048031630803548983763828957992854347054228132653994152200481090007420155720477801525807) (164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((418843047400885065187216029795679752500470011825551287571945522662820681662372927978819140585636368834109059885460723202432025981851880600 : Int) * 22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896 + (5440881495828075553795578321255924198531417708051554719850017114745529694169804273519546904274699558903493087983410150356025993824005126953125 : Int) * 5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289) * (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) = (120702809273383664171585492961277947742606271275565616093508110380914903600403478587756871085296725411950605821775710800042468167121394308758199335574490404907425 : Int) * 5968097833180744825389520790444791125689302343014018591772253613606638529089286333794459620014969782607606052394175586042696313988090274289 * 22336302157751510387370847428832174069738046965677166476992046110836687613591546629535730450781868196837963772539558218845641609381673182370532984915727426256896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) = N3.frac (120702809273383664171585492961277947742606271275565616093508110380914903600403478587756871085296725411950605821775710800042468167121394308758199335574490404907425) (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1179447881301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((120702809273383664171585492961277947742606271275565616093508110380914903600403478587756871085296725411950605821775710800042468167121394308758199335574490404907425 : Int) * 1179447881301 + (1 : Int) * 1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992) * (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) = (120702809274841884830093710571629974608729503826158274811107477999543045336263152648041004317232835984264597345145120085497239176141697368853550521299186562918817 : Int) * 1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 * 1179447881301 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) + ((q11EdgeS003G024082F03LogUp - q11EdgeS003G024082F03LogDown) / q11EdgeS003G024082F03LogDown)) = N3.frac (120702809274841884830093710571629974608729503826158274811107477999543045336263152648041004317232835984264597345145120085497239176141697368853550521299186562918817) (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G024082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((120702809274841884830093710571629974608729503826158274811107477999543045336263152648041004317232835984264597345145120085497239176141697368853550521299186562918817 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992) * (164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 : Int) = (579968031140835526226846533887028282205647949028919038720566998425448888666113569788991099322388350216037489223158959882309696271728170431816544306941034721394659924197184294353 : Int) * 1719895266146866299827555252020077403369829616357141818728387550534424946246549090474251244710203851156523210485545982851114403922388835042531039838511011821780992 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) + ((q11EdgeS003G024082F03LogUp - q11EdgeS003G024082F03LogDown) / q11EdgeS003G024082F03LogDown)) + ((q11EdgeS003G024082F03LogK : Rat) * L2.hi)) = N3.frac (579968031140835526226846533887028282205647949028919038720566998425448888666113569788991099322388350216037489223158959882309696271728170431816544306941034721394659924197184294353) (164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3887781007645 : Int) * 164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 ≤ (579968031140696459387151228606475418736545082829034111704472138087204137910192754561123226048031630803548983763828957992854347054228132653994152200481090007420155720477801525807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161658733604664735672145213018901911132285800257728843708231860173935458379940870784054250665767876162314244402324360501783208038710239344764173287097058989945612113911042015232 rfl
  have hInt114 : (579968031140696459387151228606475418736545082829034111704472138087204137910192754561123226048031630803548983763828957992854347054228132653994152200481090007420155720477801525807 : Int) * 1099511627776 < ((3887781007645 : Int)+1) * 164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363260618631076918220697703838014573607679695764448025356124915788600367021589779057173275863808251264095220702104232400523414459472249105135169181838469254387886088957984767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) + ((q11EdgeS003G024082F03LogK : Rat) * L2.lo))) = N3.frac (3887781007645) 1099511627776 := root129_rdn_cert (3887781007645 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3887781007647 : Int)-1) * 164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 < (579968031140835526226846533887028282205647949028919038720566998425448888666113569788991099322388350216037489223158959882309696271728170431816544306941034721394659924197184294353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150542346664418083967706572427340683248999807657653993305511725414113420586912111964186427232671212226128848607504523971593879020532705346802162235892013124798873479928954748927 rfl
  have hInt118 : (579968031140835526226846533887028282205647949028919038720566998425448888666113569788991099322388350216037489223158959882309696271728170431816544306941034721394659924197184294353 : Int) * 1099511627776 ≤ (3887781007647 : Int) * 164021994223295812590365910722739925705893479953493291733587985089724058746962460563111423941631684413578339623026464734183731453169711593869308456278897459200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13479647558877728622659338295399242456893672295839298428076259675610638160050348598924996708960472187449491015521940762589852432637006247067146220386884334401126520071045251072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) + ((q11EdgeS003G024082F03LogUp - q11EdgeS003G024082F03LogDown) / q11EdgeS003G024082F03LogDown)) + ((q11EdgeS003G024082F03LogK : Rat) * L2.hi))) = N3.frac (3887781007647) 1099511627776 := root129_rup_cert (3887781007647 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G024082F03LogPositive.lo = N3.frac (3887781007645) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G024082F03LogPositive.hi = N3.frac (3887781007647) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3887781007645 : Int) * 1099511627776 = (3887781007645 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) + ((q11EdgeS003G024082F03LogK : Rat) * L2.lo))) = q11EdgeS003G024082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3887781007647 : Int) * 1099511627776 = (3887781007647 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G024082F03LogY * q11EdgeS003G024082F03LogP6) / ((1 : Rat) - (q11EdgeS003G024082F03LogY ^ 2))))) + ((q11EdgeS003G024082F03LogUp - q11EdgeS003G024082F03LogDown) / q11EdgeS003G024082F03LogDown)) + ((q11EdgeS003G024082F03LogK : Rat) * L2.hi))) = q11EdgeS003G024082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G024082F03LogValue : QI := ⟨((3887781007645 : Rat) / 1099511627776), ((3887781007647 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082F03LogValue_exact : logI q11EdgeS003G024082F03LogArgument = q11EdgeS003G024082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082F03LogArgument q11EdgeS003G024082F03LogK q11EdgeS003G024082F03LogPositive q11EdgeS003G024082F03LogValue q11EdgeS003G024082F03LogK_exact q11EdgeS003G024082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F03LogArgument = N3.frac (897992408927562978926219319738074322368652601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (897992408927562978926219319738074322368652601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897992408927562978926219319738074322368652600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F03LogPositive.lo = N3.frac (3887781007645) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082F03LogPositive.hi = N3.frac (3887781007647) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G024082F03LogValue.lo = N3.frac (3887781007645) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082F03LogValue.hi = N3.frac (3887781007647) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3887781007645 : Int) * 1099511627776 = (3887781007645 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082F03LogPositive.lo = q11EdgeS003G024082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3887781007647 : Int) * 1099511627776 = (3887781007647 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G024082F03LogPositive.hi = q11EdgeS003G024082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082F03AtanMagnitude : Rat := ((29916289680968659481301 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082F03AtanReduced : Rat := ((1734364624850000000000 : Rat) / 29916289680968659481301)
def q11EdgeS003G024082F03AtanRatio : Rat := ((1734364624850000000000 : Rat) / 29916289680968659481301)
def q11EdgeS003G024082F03AtanDown : Rat := ((3983937539 : Rat) / 68719476736)
def q11EdgeS003G024082F03AtanUp : Rat := ((63743000625 : Rat) / 1099511627776)
def q11EdgeS003G024082F03AtanIndex : Nat := 0
theorem q11EdgeS003G024082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082F03AtanArgument = q11EdgeS003G024082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082F03AtanArgument = N3.frac (29916289680968659481301) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (29916289680968659481301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29916289680968659481301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082F03AtanMagnitude = N3.frac (29916289680968659481301) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29916289680968659481301 : Int) * 1734364624850000000000 = (29916289680968659481301 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082F03AtanArgument = q11EdgeS003G024082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082F03AtanMagnitude = q11EdgeS003G024082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G024082F03AtanMagnitude = N3.frac (29916289680968659481301) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (29916289680968659481301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28181925056118659481300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (29916289680968659481301 : Int) = (1734364624850000000000 : Int) * 1 * (29916289680968659481301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082F03AtanMagnitude) = N3.frac (1734364624850000000000) (29916289680968659481301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082F03AtanReduced = N3.frac (1734364624850000000000) (29916289680968659481301) := rfl
  have hInt14 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 29916289680968659481301 = (1734364624850000000000 : Int) * 29916289680968659481301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082F03AtanMagnitude) = q11EdgeS003G024082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082F03AtanIndex_exact : atIdx q11EdgeS003G024082F03AtanReduced = q11EdgeS003G024082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G024082F03AtanReduced = N3.frac (1734364624850000000000) (29916289680968659481301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29916289680968659481301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29916289680968659481300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1734364624850000000000 : Int) * 8 < (1 : Int) * 29916289680968659481301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16041372682168659481300 rfl
  have hBridge13 : q11EdgeS003G024082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G024082F03AtanIndex]
theorem q11EdgeS003G024082F03AtanRatio_exact : (q11EdgeS003G024082F03AtanReduced - (q11EdgeS003G024082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082F03AtanReduced * ((q11EdgeS003G024082F03AtanIndex : Rat) / 4)) = q11EdgeS003G024082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G024082F03AtanReduced = N3.frac (1734364624850000000000) (29916289680968659481301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G024082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G024082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G024082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 1 - (0 : Int) * 29916289680968659481301) * (29916289680968659481301 : Int) = (1734364624850000000000 : Int) * 29916289680968659481301 * 1 := rfl
  have hBridge16 : (q11EdgeS003G024082F03AtanReduced - ((q11EdgeS003G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1734364624850000000000) (29916289680968659481301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29916289680968659481301 * 1 := rfl
  have hBridge22 : (q11EdgeS003G024082F03AtanReduced * ((q11EdgeS003G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082F03AtanReduced * ((q11EdgeS003G024082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1734364624850000000000 : Int) * 1 * (29916289680968659481301 : Int) = (1734364624850000000000 : Int) * 29916289680968659481301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F03AtanReduced - ((q11EdgeS003G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F03AtanReduced * ((q11EdgeS003G024082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1734364624850000000000) (29916289680968659481301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082F03AtanRatio = N3.frac (1734364624850000000000) (29916289680968659481301) := rfl
  have hInt35 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29916289680968659481301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1734364624850000000000 : Int) * 29916289680968659481301 = (1734364624850000000000 : Int) * 29916289680968659481301 := rfl
  have hBridge38 : ((q11EdgeS003G024082F03AtanReduced - ((q11EdgeS003G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F03AtanReduced * ((q11EdgeS003G024082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082F03AtanDown_exact : rdn q11EdgeS003G024082F03AtanRatio = q11EdgeS003G024082F03AtanDown := by
  have hBridge1 : q11EdgeS003G024082F03AtanRatio = N3.frac (1734364624850000000000) (29916289680968659481301) := rfl
  have hInt2 : 0 < (29916289680968659481301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63743000624 : Int) * 29916289680968659481301 ≤ (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24185057592586840668176 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 < ((63743000624 : Int)+1) * 29916289680968659481301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5731232088381818813124 rfl
  have hBridge5 : (rdn q11EdgeS003G024082F03AtanRatio) = N3.frac (63743000624) 1099511627776 := root129_rdn_cert (63743000624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63743000624 : Int) * 68719476736 = (3983937539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082F03AtanRatio) = q11EdgeS003G024082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082F03AtanUp_exact : rup q11EdgeS003G024082F03AtanRatio = q11EdgeS003G024082F03AtanUp := by
  have hBridge1 : q11EdgeS003G024082F03AtanRatio = N3.frac (1734364624850000000000) (29916289680968659481301) := rfl
  have hInt2 : 0 < (29916289680968659481301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63743000625 : Int)-1) * 29916289680968659481301 < (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24185057592586840668175 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 ≤ (63743000625 : Int) * 29916289680968659481301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5731232088381818813125 rfl
  have hBridge5 : (rup q11EdgeS003G024082F03AtanRatio) = N3.frac (63743000625) 1099511627776 := root129_rup_cert (63743000625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F03AtanUp = N3.frac (63743000625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63743000625 : Int) * 1099511627776 = (63743000625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082F03AtanRatio) = q11EdgeS003G024082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082F03AtanH0 : Rat := ((8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS003G024082F03AtanH1 : Rat := ((573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS003G024082F03AtanH2 : Rat := ((72806668613319511560993938952220866637587404329054957663497777323773 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G024082F03AtanH3 : Rat := ((2202018321174709456502845171453570438777623535 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G024082F03AtanH4 : Rat := ((51803185486734216961967 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G024082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F03AtanP1 : Rat := ((15871758314653376521 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G024082F03AtanP2 : Rat := ((251912711998768591055135192066194063441 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G024082F03AtanP3 : Rat := ((3998297681233336794202838395378278415734011877355933868761 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G024082F03AtanP4 : Rat := ((63460014466574528866237611888061153139030533457240472060541085378831132760481 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G024082F03AtanP5 : Rat := ((1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G024082F03AtanP6 : Rat := ((15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G024082F03AtanH6_exact : hsum (-q11EdgeS003G024082F03AtanDown ^ 2) 6 0 = q11EdgeS003G024082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge8 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (-15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082F03AtanH5_exact : hsum (-q11EdgeS003G024082F03AtanDown ^ 2) 5 1 = q11EdgeS003G024082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge8 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (-15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15871758314653376521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH6)) = q11EdgeS003G024082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F03AtanDown ^ 2) 5 0 q11EdgeS003G024082F03AtanH6 q11EdgeS003G024082F03AtanH5 q11EdgeS003G024082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1102e842d4b60827 : q11EdgeS003G024082F03AtanH4 = N3.frac (51803185486734216961967) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanH4_exact : hsum (-q11EdgeS003G024082F03AtanDown ^ 2) 4 2 = q11EdgeS003G024082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge8 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (-15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F03AtanH4 = N3.frac (51803185486734216961967) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1102e842d4b60827
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15871758314653376521 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-15871758314653376521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH5) = N3.frac (-15871758314653376521) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-15871758314653376521 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51803185486734216961967 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH5)) = N3.frac (51803185486734216961967) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51803185486734216961967 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51803185486734216961967 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH5)) = q11EdgeS003G024082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F03AtanDown ^ 2) 4 1 q11EdgeS003G024082F03AtanH5 q11EdgeS003G024082F03AtanH4 q11EdgeS003G024082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd1abad13424024a : q11EdgeS003G024082F03AtanH3 = N3.frac (2202018321174709456502845171453570438777623535) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanH3_exact : hsum (-q11EdgeS003G024082F03AtanDown ^ 2) 3 3 = q11EdgeS003G024082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge8 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (-15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F03AtanH3 = N3.frac (2202018321174709456502845171453570438777623535) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_dd1abad13424024a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F03AtanH4 = N3.frac (51803185486734216961967) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1102e842d4b60827
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15871758314653376521 : Int) * (51803185486734216961967 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-822207639974604929884419648373907187776807 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH4) = N3.frac (-822207639974604929884419648373907187776807) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-822207639974604929884419648373907187776807 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2202018321174709456502845171453570438777623535 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH4)) = N3.frac (2202018321174709456502845171453570438777623535) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2202018321174709456502845171453570438777623535 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2202018321174709456502845171453570438777623535 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH4)) = q11EdgeS003G024082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F03AtanDown ^ 2) 3 2 q11EdgeS003G024082F03AtanH4 q11EdgeS003G024082F03AtanH3 q11EdgeS003G024082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0c72fd51cf602af : q11EdgeS003G024082F03AtanH2 = N3.frac (72806668613319511560993938952220866637587404329054957663497777323773) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanH2_exact : hsum (-q11EdgeS003G024082F03AtanDown ^ 2) 2 4 = q11EdgeS003G024082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge8 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (-15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F03AtanH2 = N3.frac (72806668613319511560993938952220866637587404329054957663497777323773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c0c72fd51cf602af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F03AtanH3 = N3.frac (2202018321174709456502845171453570438777623535) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_dd1abad13424024a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15871758314653376521 : Int) * (2202018321174709456502845171453570438777623535 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-34949902598123764132650846512548591881379356705115287147946021735 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH3) = N3.frac (-34949902598123764132650846512548591881379356705115287147946021735) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-34949902598123764132650846512548591881379356705115287147946021735 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72806668613319511560993938952220866637587404329054957663497777323773 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH3)) = N3.frac (72806668613319511560993938952220866637587404329054957663497777323773) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72806668613319511560993938952220866637587404329054957663497777323773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72806668613319511560993938952220866637587404329054957663497777323773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH3)) = q11EdgeS003G024082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F03AtanDown ^ 2) 2 3 q11EdgeS003G024082F03AtanH3 q11EdgeS003G024082F03AtanH2 q11EdgeS003G024082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cce226ecf8a9fbb3 : q11EdgeS003G024082F03AtanH1 = N3.frac (573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanH1_exact : hsum (-q11EdgeS003G024082F03AtanDown ^ 2) 1 5 = q11EdgeS003G024082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge8 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (-15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F03AtanH1 = N3.frac (573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_cce226ecf8a9fbb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F03AtanH2 = N3.frac (72806668613319511560993938952220866637587404329054957663497777323773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c0c72fd51cf602af
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15871758314653376521 : Int) * (72806668613319511560993938952220866637587404329054957663497777323773 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-1155569847925666976600795265393661487954101564628629442132477129015093249037761493333733 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH2) = N3.frac (-1155569847925666976600795265393661487954101564628629442132477129015093249037761493333733) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-1155569847925666976600795265393661487954101564628629442132477129015093249037761493333733 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH2)) = N3.frac (573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH2)) = q11EdgeS003G024082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F03AtanDown ^ 2) 1 4 q11EdgeS003G024082F03AtanH2 q11EdgeS003G024082F03AtanH1 q11EdgeS003G024082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a054a901a1e9d86a : q11EdgeS003G024082F03AtanH0 = N3.frac (8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanH0_exact : hsum (-q11EdgeS003G024082F03AtanDown ^ 2) 0 6 = q11EdgeS003G024082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge8 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (-15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F03AtanH0 = N3.frac (8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a054a901a1e9d86a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F03AtanH1 = N3.frac (573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_cce226ecf8a9fbb3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15871758314653376521 : Int) * (573252768205377904712865701344184408828072752606307984201603416182584125800438287247345947 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-9098529390161771517981975206946561562250626940398561779329182866298898343364620207367299917128322919334310387 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH1) = N3.frac (-9098529390161771517981975206946561562250626940398561779329182866298898343364620207367299917128322919334310387) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-9098529390161771517981975206946561562250626940398561779329182866298898343364620207367299917128322919334310387 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH1)) = N3.frac (8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F03AtanDown ^ 2)) * q11EdgeS003G024082F03AtanH1)) = q11EdgeS003G024082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F03AtanDown ^ 2) 0 5 q11EdgeS003G024082F03AtanH1 q11EdgeS003G024082F03AtanH0 q11EdgeS003G024082F03AtanH1_exact hBridge33
theorem q11EdgeS003G024082F03AtanP0_exact : (q11EdgeS003G024082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_30f14a8135ea615f : q11EdgeS003G024082F03AtanP1 = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanP1_exact : (q11EdgeS003G024082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G024082F03AtanP1 = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_30f14a8135ea615f
  have hBridge2 : q11EdgeS003G024082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge10 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15871758314653376521 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F03AtanP0 * (q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15871758314653376521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (15871758314653376521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F03AtanP0 * (q11EdgeS003G024082F03AtanDown ^ 2)) = q11EdgeS003G024082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03AtanDown ^ 2) 0 q11EdgeS003G024082F03AtanP0 q11EdgeS003G024082F03AtanP1 q11EdgeS003G024082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1e7e721fa8e11b5 : q11EdgeS003G024082F03AtanP2 = N3.frac (251912711998768591055135192066194063441) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanP2_exact : (q11EdgeS003G024082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G024082F03AtanP2 = N3.frac (251912711998768591055135192066194063441) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b1e7e721fa8e11b5
  have hBridge2 : q11EdgeS003G024082F03AtanP1 = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_30f14a8135ea615f
  have hBridge3 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge10 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15871758314653376521 : Int) * (15871758314653376521 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (251912711998768591055135192066194063441 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F03AtanP1 * (q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (251912711998768591055135192066194063441) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251912711998768591055135192066194063441 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (251912711998768591055135192066194063441 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F03AtanP1 * (q11EdgeS003G024082F03AtanDown ^ 2)) = q11EdgeS003G024082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03AtanDown ^ 2) 1 q11EdgeS003G024082F03AtanP1 q11EdgeS003G024082F03AtanP2 q11EdgeS003G024082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8200b00a0a3436c7 : q11EdgeS003G024082F03AtanP3 = N3.frac (3998297681233336794202838395378278415734011877355933868761) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanP3_exact : (q11EdgeS003G024082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G024082F03AtanP3 = N3.frac (3998297681233336794202838395378278415734011877355933868761) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8200b00a0a3436c7
  have hBridge2 : q11EdgeS003G024082F03AtanP2 = N3.frac (251912711998768591055135192066194063441) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b1e7e721fa8e11b5
  have hBridge3 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge10 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (251912711998768591055135192066194063441 : Int) * (15871758314653376521 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (3998297681233336794202838395378278415734011877355933868761 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F03AtanP2 * (q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (3998297681233336794202838395378278415734011877355933868761) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3998297681233336794202838395378278415734011877355933868761 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (3998297681233336794202838395378278415734011877355933868761 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F03AtanP2 * (q11EdgeS003G024082F03AtanDown ^ 2)) = q11EdgeS003G024082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03AtanDown ^ 2) 2 q11EdgeS003G024082F03AtanP2 q11EdgeS003G024082F03AtanP3 q11EdgeS003G024082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_836717f8155aae91 : q11EdgeS003G024082F03AtanP4 = N3.frac (63460014466574528866237611888061153139030533457240472060541085378831132760481) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanP4_exact : (q11EdgeS003G024082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G024082F03AtanP4 = N3.frac (63460014466574528866237611888061153139030533457240472060541085378831132760481) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_836717f8155aae91
  have hBridge2 : q11EdgeS003G024082F03AtanP3 = N3.frac (3998297681233336794202838395378278415734011877355933868761) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8200b00a0a3436c7
  have hBridge3 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge10 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3998297681233336794202838395378278415734011877355933868761 : Int) * (15871758314653376521 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (63460014466574528866237611888061153139030533457240472060541085378831132760481 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F03AtanP3 * (q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (63460014466574528866237611888061153139030533457240472060541085378831132760481) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63460014466574528866237611888061153139030533457240472060541085378831132760481 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (63460014466574528866237611888061153139030533457240472060541085378831132760481 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F03AtanP3 * (q11EdgeS003G024082F03AtanDown ^ 2)) = q11EdgeS003G024082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03AtanDown ^ 2) 3 q11EdgeS003G024082F03AtanP3 q11EdgeS003G024082F03AtanP4 q11EdgeS003G024082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3e4f841841f1ee10 : q11EdgeS003G024082F03AtanP5 = N3.frac (1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanP5_exact : (q11EdgeS003G024082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G024082F03AtanP5 = N3.frac (1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3e4f841841f1ee10
  have hBridge2 : q11EdgeS003G024082F03AtanP4 = N3.frac (63460014466574528866237611888061153139030533457240472060541085378831132760481) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_836717f8155aae91
  have hBridge3 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge10 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63460014466574528866237611888061153139030533457240472060541085378831132760481 : Int) * (15871758314653376521 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F03AtanP4 * (q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F03AtanP4 * (q11EdgeS003G024082F03AtanDown ^ 2)) = q11EdgeS003G024082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03AtanDown ^ 2) 4 q11EdgeS003G024082F03AtanP4 q11EdgeS003G024082F03AtanP5 q11EdgeS003G024082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a23f735fd8203e0 : q11EdgeS003G024082F03AtanP6 = N3.frac (15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanP6_exact : (q11EdgeS003G024082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G024082F03AtanP6 = N3.frac (15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_6a23f735fd8203e0
  have hBridge2 : q11EdgeS003G024082F03AtanP5 = N3.frac (1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3e4f841841f1ee10
  have hBridge3 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3983937539 : Int) * (3983937539 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (15871758314653376521 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F03AtanDown ^ 2) = (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanDown) := pow_two q11EdgeS003G024082F03AtanDown
  have hBridge10 : (q11EdgeS003G024082F03AtanDown ^ 2) = N3.frac (15871758314653376521) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1007222012257877837108119946841676249889604704973039625187243565095360906735586734958566202066601 : Int) * (15871758314653376521 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F03AtanP5 * (q11EdgeS003G024082F03AtanDown ^ 2)) = N3.frac (15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F03AtanP5 * (q11EdgeS003G024082F03AtanDown ^ 2)) = q11EdgeS003G024082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F03AtanDown ^ 2) 5 q11EdgeS003G024082F03AtanP5 q11EdgeS003G024082F03AtanP6 q11EdgeS003G024082F03AtanP5_exact hBridge19
def q11EdgeS003G024082F03AtanSeries : QI := ⟨((1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Rat) / (45045 * 2 ^ 468)), ((1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS003G024082F03AtanShifted : QI := ⟨((1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Rat) / (45045 * 2 ^ 468)), ((1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS003G024082F03AtanPositive : QI := ⟨((990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017 : Rat) / (859165191650390625 * 2 ^ 468)), ((990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS003G024082F03AtanValue : QI := ⟨((1663437094777 : Rat) / 1099511627776), ((1663437094779 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_26961e6708801c79 : q11EdgeS003G024082F03AtanSeries.lo = N3.frac (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d457c542dd6f300 : q11EdgeS003G024082F03AtanSeries.hi = N3.frac (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanSeries_exact : atser q11EdgeS003G024082F03AtanRatio = q11EdgeS003G024082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082F03AtanRatio q11EdgeS003G024082F03AtanDown q11EdgeS003G024082F03AtanUp q11EdgeS003G024082F03AtanH0 q11EdgeS003G024082F03AtanP6 q11EdgeS003G024082F03AtanSeries
    q11EdgeS003G024082F03AtanDown_exact q11EdgeS003G024082F03AtanUp_exact q11EdgeS003G024082F03AtanH0_exact q11EdgeS003G024082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F03AtanDown = N3.frac (3983937539) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G024082F03AtanUp = N3.frac (63743000625) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082F03AtanH0 = N3.frac (8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a054a901a1e9d86a
  have hBridge7 : q11EdgeS003G024082F03AtanP6 = N3.frac (15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_6a23f735fd8203e0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3983937539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3983937539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3983937539 : Int) * (8128601519921170363119068292668106238294489405026929790221434033492805373678753636394349729486095233086320381453 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (32383840734786406930444317297865106910781495677524560897180566168444170614619709138764206494794149977621546595051406064167 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanH0) = N3.frac (32383840734786406930444317297865106910781495677524560897180566168444170614619709138764206494794149977621546595051406064167) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3983937539 : Int) * (15986384347755877687360812059246321172599794424290555373117592890145279848452771302729040690950955467725172771675121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (63688756715906671526569245000355310967170819230614036994121329776369283551911226661524158354138009095787618740337190464267219 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanP6) = N3.frac (63688756715906671526569245000355310967170819230614036994121329776369283551911226661524158354138009095787618740337190464267219) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63688756715906671526569245000355310967170819230614036994121329776369283551911226661524158354138009095787618740337190464267219 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (63688756715906671526569245000355310967170819230614036994121329776369283551911226661524158354138009095787618740337190464267219 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanP6) / (13 : Rat)) = N3.frac (63688756715906671526569245000355310967170819230614036994121329776369283551911226661524158354138009095787618740337190464267219) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((32383840734786406930444317297865106910781495677524560897180566168444170614619709138764206494794149977621546595051406064167 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (63688756715906671526569245000355310967170819230614036994121329776369283551911226661524158354138009095787618740337190464267219 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanH0) - ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanP6) / (13 : Rat))) = N3.frac (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((32383840734786406930444317297865106910781495677524560897180566168444170614619709138764206494794149977621546595051406064167 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (63688756715906671526569245000355310967170819230614036994121329776369283551911226661524158354138009095787618740337190464267219 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1988068732943072631658904971196409151410607713597070756503825747615332177157324255012880518857655711821996925161989074325295617560898111727919851 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanH0) + ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanP6) / (13 : Rat))) = N3.frac (1988068732943072631658904971196409151410607713597070756503825747615332177157324255012880518857655711821996925161989074325295617560898111727919851) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63743000625 : Int) * 68719476736 - (3983937539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G024082F03AtanUp - q11EdgeS003G024082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1988068732943072631658904971196409151410607713597070756503825747615332177157324255012880518857655711821996925161989074325295617560898111727919851 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanH0) + ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F03AtanUp - q11EdgeS003G024082F03AtanDown)) = N3.frac (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082F03AtanSeries.lo = N3.frac (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_26961e6708801c79
  have hBridge52 : q11EdgeS003G024082F03AtanSeries.hi = N3.frac (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1d457c542dd6f300
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanH0) - ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanP6) / (13 : Rat))) = q11EdgeS003G024082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanH0) + ((q11EdgeS003G024082F03AtanDown * q11EdgeS003G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F03AtanUp - q11EdgeS003G024082F03AtanDown)) = q11EdgeS003G024082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cdd09eba7b183cf8 : q11EdgeS003G024082F03AtanShifted.lo = N3.frac (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb8969e3414b75ee : q11EdgeS003G024082F03AtanShifted.hi = N3.frac (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanShifted_exact : atanS q11EdgeS003G024082F03AtanReduced = q11EdgeS003G024082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082F03AtanReduced q11EdgeS003G024082F03AtanRatio q11EdgeS003G024082F03AtanIndex q11EdgeS003G024082F03AtanSeries q11EdgeS003G024082F03AtanShifted
    q11EdgeS003G024082F03AtanIndex_exact q11EdgeS003G024082F03AtanRatio_exact q11EdgeS003G024082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F03AtanSeries.lo = N3.frac (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_26961e6708801c79
  have hBridge5 : q11EdgeS003G024082F03AtanSeries.hi = N3.frac (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1d457c542dd6f300
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G024082F03AtanSeries.lo) = N3.frac (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G024082F03AtanSeries.hi) = N3.frac (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G024082F03AtanShifted.lo = N3.frac (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cdd09eba7b183cf8
  have hBridge17 : q11EdgeS003G024082F03AtanShifted.hi = N3.frac (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bb8969e3414b75ee
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G024082F03AtanSeries.lo) = q11EdgeS003G024082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G024082F03AtanSeries.hi) = q11EdgeS003G024082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G024082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a16ef797870bf36e : q11EdgeS003G024082F03AtanPositive.lo = N3.frac (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b6e41fd3921c6e2 : q11EdgeS003G024082F03AtanPositive.hi = N3.frac (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F03AtanPositive_exact : atanP q11EdgeS003G024082F03AtanMagnitude = q11EdgeS003G024082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082F03AtanMagnitude q11EdgeS003G024082F03AtanReduced q11EdgeS003G024082F03AtanShifted q11EdgeS003G024082F03AtanPositive
    q11EdgeS003G024082F03AtanReduced_exact q11EdgeS003G024082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F03AtanMagnitude = N3.frac (29916289680968659481301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (29916289680968659481301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28181925056118659481300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082F03AtanShifted.lo = N3.frac (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cdd09eba7b183cf8
  have hBridge24 : q11EdgeS003G024082F03AtanShifted.hi = N3.frac (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bb8969e3414b75ee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1988068732974296358251822997533836568141789014952394333518901662022470740334520659215406620405114623602737166985838321099734723534157146962715371 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F03AtanShifted.hi) = N3.frac (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1988068732943072190295820929963175472285739861134765754010048479460055807896508904773745504112854947459579530985586040517097747024168194356092181 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F03AtanShifted.lo) = N3.frac (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082F03AtanPositive.lo = N3.frac (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a16ef797870bf36e
  have hBridge46 : q11EdgeS003G024082F03AtanPositive.hi = N3.frac (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7b6e41fd3921c6e2
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F03AtanShifted.hi) = q11EdgeS003G024082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F03AtanShifted.lo) = q11EdgeS003G024082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082F03AtanValue_exact : atanI q11EdgeS003G024082F03AtanArgument = q11EdgeS003G024082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082F03AtanArgument q11EdgeS003G024082F03AtanMagnitude q11EdgeS003G024082F03AtanPositive q11EdgeS003G024082F03AtanValue
    q11EdgeS003G024082F03AtanMagnitude_exact q11EdgeS003G024082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F03AtanArgument = N3.frac (29916289680968659481301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (29916289680968659481301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29916289680968659481301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F03AtanPositive.lo = N3.frac (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a16ef797870bf36e
  have hBridge10 : q11EdgeS003G024082F03AtanPositive.hi = N3.frac (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7b6e41fd3921c6e2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1663437094777 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289310821760769568340774807587360086608206173229379747928466465971736369595967503050044775538634695417683415256592750690233316804442741568587819506099596296192 rfl
  have hInt13 : (990652180706953309796364090064570841390596406613363264701625716803777230690079412566893100158336249162978781298297301471202412960182013130523468324926750774017 : Int) * 1099511627776 < ((1663437094777 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 365498184957142679355111010938943198390989328613825092579128054470101565065392686074520742049394900796007540458492449010088005802776202021812180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS003G024082F03AtanPositive.lo) = N3.frac (1663437094777) 1099511627776 := root129_rdn_cert (1663437094777 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1663437094779 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289320081415364385038346647630260360608934090934287048002604762007849269748908918834419265753329549095875060352787301885187803571205783577510464283618725330943 rfl
  have hInt17 : (990652180707548863540254019260503639473254019334413294987493070017995370760957147941503357876157890733280366286754956635014645519480800194062290933751419710719 : Int) * 1099511627776 ≤ (1663437094779 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 365488925302547862657539170896042924390261410908917792504989758433988664912451270290146251834700047117815895362297897815133519036013160012889535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS003G024082F03AtanPositive.hi) = N3.frac (1663437094779) 1099511627776 := root129_rup_cert (1663437094779 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082F03AtanValue.lo = N3.frac (1663437094777) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082F03AtanValue.hi = N3.frac (1663437094779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663437094777 : Int) * 1099511627776 = (1663437094777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082F03AtanPositive.lo) = q11EdgeS003G024082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663437094779 : Int) * 1099511627776 = (1663437094779 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082F03AtanPositive.hi) = q11EdgeS003G024082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082F03 : EV := ⟨⟨((1375719906587 : Rat) / 274877906944), ((5502879626355 : Rat) / 1099511627776)⟩, ⟨((3887781007645 : Rat) / 2199023255552), ((3887781007647 : Rat) / 2199023255552)⟩, ⟨((1663437094777 : Rat) / 1099511627776), ((1663437094779 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082F03AtU_exact : edge q11EdgeS003G024082F03U q11EdgeS003G024082Y = q11EdgeS003G024082F03 := by
  refine q11Edge082_exact q11EdgeS003G024082F03U q11EdgeS003G024082Y q11EdgeS003G024082F03LogArgument q11EdgeS003G024082F03AtanArgument q11EdgeS003G024082F03LogValue q11EdgeS003G024082F03AtanValue q11EdgeS003G024082F03
    q11EdgeS003G024082F03LogArgument_exact q11EdgeS003G024082F03AtanArgument_exact q11EdgeS003G024082F03LogValue_exact q11EdgeS003G024082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F03U = N3.frac (29916289680968659481301) (5114720186568947245000) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (5114720186568947245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5114720186568947244999 rfl
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (29916289680968659481301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29916289680968659481301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082F03LogValue.lo = N3.frac (3887781007645) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082F03LogValue.hi = N3.frac (3887781007647) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3887781007645 : Int) * (2199023255552 : Int) = (3887781007645 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.lo) = N3.frac (3887781007645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3887781007647 : Int) * (2199023255552 : Int) = (3887781007647 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.hi) = N3.frac (3887781007647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082F03AtanValue.lo = N3.frac (1663437094777) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082F03AtanValue.hi = N3.frac (1663437094779) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3887781007645 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1688757752093 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.lo) - (1 : Rat)) = N3.frac (1688757752093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29916289680968659481301 : Int) * (1688757752093 : Int) * (11247388635906379195609241354240000 : Int) = (50521366112595645508425448127112993 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.lo) - (1 : Rat))) = N3.frac (50521366112595645508425448127112993) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1663437094777 : Int) * (8787022371801858746569719808 : Int) = (4507822582569508592825703125 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082F03AtanValue.lo) = N3.frac (4507822582569508592825703125) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50521366112595645508425448127112993 : Int) * 8787022371801858746569719808 + (4507822582569508592825703125 : Int) * 11247388635906379195609241354240000) * (11247388635906379195609241354240000 : Int) = (56291379018284616507242348127112993 : Int) * 11247388635906379195609241354240000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F03AtanValue.lo)) = N3.frac (56291379018284616507242348127112993) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3887781007647 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1688757752095 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.hi) - (1 : Rat)) = N3.frac (1688757752095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2249477727181275839121848270848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29916289680968659481301 : Int) * (1688757752095 : Int) * (2249477727181275839121848270848000 : Int) = (10104273222531095617557477089215119 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.hi) - (1 : Rat))) = N3.frac (10104273222531095617557477089215119) (2249477727181275839121848270848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1663437094779 : Int) * (8787022371801858746569719808 : Int) = (4507822582574928482278359375 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082F03AtanValue.hi) = N3.frac (4507822582574928482278359375) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2249477727181275839121848270848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2249477727181275839121848270848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10104273222531095617557477089215119 : Int) * 8787022371801858746569719808 + (4507822582574928482278359375 : Int) * 2249477727181275839121848270848000) * (2249477727181275839121848270848000 : Int) = (11258275803670277309020737089215119 : Int) * 2249477727181275839121848270848000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F03AtanValue.hi)) = N3.frac (11258275803670277309020737089215119) (2249477727181275839121848270848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11247388635906379195609241354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5502879626348 : Int) * 11247388635906379195609241354240000 ≤ (56291379018284616507242348127112993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2654198894171016526511187393773568 rfl
  have hInt80 : (56291379018284616507242348127112993 : Int) * 1099511627776 < ((5502879626348 : Int)+1) * 11247388635906379195609241354240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8593189741735362669098053960466431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F03AtanValue.lo))) = N3.frac (5502879626348) 1099511627776 := root129_rdn_cert (5502879626348 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2249477727181275839121848270848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5502879626355 : Int)-1) * 2249477727181275839121848270848000 < (11258275803670277309020737089215119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1716860018863377340328395191353343 rfl
  have hInt84 : (11258275803670277309020737089215119 : Int) * 1099511627776 ≤ (5502879626355 : Int) * 2249477727181275839121848270848000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532617708317898498793453079494656 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F03AtanValue.hi))) = N3.frac (5502879626355) 1099511627776 := root129_rup_cert (5502879626355 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082F03.g.lo = N3.frac (1375719906587) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5502879626348 : Int) * 274877906944 = (1375719906587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F03AtanValue.lo))) = q11EdgeS003G024082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082F03.g.hi = N3.frac (5502879626355) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5502879626355 : Int) * 1099511627776 = (5502879626355 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F03AtanValue.hi))) = q11EdgeS003G024082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082F03.l.lo = N3.frac (3887781007645) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3887781007645 : Int) * 2199023255552 = (3887781007645 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.lo) = q11EdgeS003G024082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082F03.l.hi = N3.frac (3887781007647) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3887781007647 : Int) * 2199023255552 = (3887781007647 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F03LogValue.hi) = q11EdgeS003G024082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082F03.a.lo = N3.frac (1663437094777) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1663437094777 : Int) * 1099511627776 = (1663437094777 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082F03AtanValue.lo = q11EdgeS003G024082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082F03.a.hi = N3.frac (1663437094779) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1663437094779 : Int) * 1099511627776 = (1663437094779 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082F03AtanValue.hi = q11EdgeS003G024082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082F03_exact : edge (q11EdgeS003G024082X + frequencyEdge 3) q11EdgeS003G024082Y = q11EdgeS003G024082F03 := by
  rw [q11EdgeS003G024082F03U_exact]
  exact q11EdgeS003G024082F03AtU_exact

end Li2Lean.P0.Q11Data
end
