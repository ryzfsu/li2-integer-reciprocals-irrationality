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
def q11EdgeS003G024082F04U : Rat := ((35031009867537606726301 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082F04LogArgument : Rat := ((1230179672991448251994043319816098078325142601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082F04AtanArgument : Rat := ((35031009867537606726301 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082F04U_exact : q11EdgeS003G024082X + frequencyEdge 4 = q11EdgeS003G024082F04U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 2 + (9 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (35031009867537606726301 : Int) * 5114720186568947245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G024082X + frequencyEdge 4) = N3.frac (35031009867537606726301) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082F04U = N3.frac (35031009867537606726301) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35031009867537606726301 : Int) * 5114720186568947245000 = (35031009867537606726301 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X + frequencyEdge 4) = q11EdgeS003G024082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082F04LogArgument_exact : q11EdgeS003G024082F04U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082F04LogArgument := by
  have hBridge1 : q11EdgeS003G024082F04U = N3.frac (35031009867537606726301) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35031009867537606726301 : Int) * (35031009867537606726301 : Int) * (26160362586895886513864876107593090025000000 : Int) = (1227171652339517170756520819816098078325142601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082F04U * q11EdgeS003G024082F04U) = N3.frac (1227171652339517170756520819816098078325142601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04U ^ 2) = (q11EdgeS003G024082F04U * q11EdgeS003G024082F04U) := pow_two q11EdgeS003G024082F04U
  have hBridge8 : (q11EdgeS003G024082F04U ^ 2) = N3.frac (1227171652339517170756520819816098078325142601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1227171652339517170756520819816098078325142601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (1230179672991448251994043319816098078325142601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082F04U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (1230179672991448251994043319816098078325142601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082F04LogArgument = N3.frac (1230179672991448251994043319816098078325142601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1230179672991448251994043319816098078325142601 : Int) * 26160362586895886513864876107593090025000000 = (1230179672991448251994043319816098078325142601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082F04U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082F04AtanArgument_exact : q11EdgeS003G024082F04U / q11EdgeS003G024082Y = q11EdgeS003G024082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G024082F04U = N3.frac (35031009867537606726301) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35031009867537606726301 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (35031009867537606726301 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082F04U / q11EdgeS003G024082Y) = N3.frac (35031009867537606726301) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082F04AtanArgument = N3.frac (35031009867537606726301) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35031009867537606726301 : Int) * 1734364624850000000000 = (35031009867537606726301 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082F04U / q11EdgeS003G024082Y) = q11EdgeS003G024082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082F04LogK : Int := 6
def q11EdgeS003G024082F04LogDown : Rat := ((807875876513 : Rat) / 1099511627776)
def q11EdgeS003G024082F04LogUp : Rat := ((403937938257 : Rat) / 549755813888)
def q11EdgeS003G024082F04LogY : Rat := ((-291635751263 : Rat) / 1907387504289)
theorem q11EdgeS003G024082F04LogK_exact : logRed q11EdgeS003G024082F04LogArgument = q11EdgeS003G024082F04LogK := by
  have hBridge1 : q11EdgeS003G024082F04LogArgument = N3.frac (1230179672991448251994043319816098078325142601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10941576729612242811172384160420915541382599 : Int) * 1230179672991448251994043319816098078325142601 + (514522887002628739318830637965178773523841335 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082F04LogArgument.num = (1230179672991448251994043319816098078325142601 : Int) ∧ q11EdgeS003G024082F04LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (-10941576729612242811172384160420915541382599) (514522887002628739318830637965178773523841335) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1230179672991448251994043319816098078325142601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1230179672991448251994043319816098078325142601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1230179672991448251994043319816098078325142601 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1230179672991448251994043319816098078325142601 : Int) * 1 * (837131602780668368443676035442978880800000000 : Int) = (1230179672991448251994043319816098078325142601 : Int) * 26160362586895886513864876107593090025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082F04LogArgument / pow2z (5 : Int)) = N3.frac (1230179672991448251994043319816098078325142601) (837131602780668368443676035442978880800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (837131602780668368443676035442978880800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837131602780668368443676035442978880799999999 rfl
  have hInt41 : (4 : Int) * 837131602780668368443676035442978880800000000 < (1230179672991448251994043319816098078325142601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342012607851671282207425817676378711775427802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G024082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G024082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1230179672991448251994043319816098078325142601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G024082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G024082F04LogDown_exact : rdn (q11EdgeS003G024082F04LogArgument / pow2z q11EdgeS003G024082F04LogK) = q11EdgeS003G024082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogArgument = N3.frac (1230179672991448251994043319816098078325142601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1674263205561336736887352070885957761600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1230179672991448251994043319816098078325142601 : Int) * 1 * (1674263205561336736887352070885957761600000000 : Int) = (1230179672991448251994043319816098078325142601 : Int) * 26160362586895886513864876107593090025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F04LogArgument / pow2z q11EdgeS003G024082F04LogK) = N3.frac (1230179672991448251994043319816098078325142601) (1674263205561336736887352070885957761600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1674263205561336736887352070885957761600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (807875876513 : Int) * 1674263205561336736887352070885957761600000000 ≤ (1230179672991448251994043319816098078325142601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444638380823594816238119952047591712032485376 rfl
  have hInt18 : (1230179672991448251994043319816098078325142601 : Int) * 1099511627776 < ((807875876513 : Int)+1) * 1674263205561336736887352070885957761600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229624824737741920649232118838366049567514623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082F04LogArgument / pow2z q11EdgeS003G024082F04LogK)) = N3.frac (807875876513) 1099511627776 := root129_rdn_cert (807875876513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F04LogDown = N3.frac (807875876513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (807875876513 : Int) * 1099511627776 = (807875876513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082F04LogArgument / pow2z q11EdgeS003G024082F04LogK)) = q11EdgeS003G024082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F04LogUp_exact : rup (q11EdgeS003G024082F04LogArgument / pow2z q11EdgeS003G024082F04LogK) = q11EdgeS003G024082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogArgument = N3.frac (1230179672991448251994043319816098078325142601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1674263205561336736887352070885957761600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1230179672991448251994043319816098078325142601 : Int) * 1 * (1674263205561336736887352070885957761600000000 : Int) = (1230179672991448251994043319816098078325142601 : Int) * 26160362586895886513864876107593090025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F04LogArgument / pow2z q11EdgeS003G024082F04LogK) = N3.frac (1230179672991448251994043319816098078325142601) (1674263205561336736887352070885957761600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1674263205561336736887352070885957761600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((807875876514 : Int)-1) * 1674263205561336736887352070885957761600000000 < (1230179672991448251994043319816098078325142601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1444638380823594816238119952047591712032485375 rfl
  have hInt18 : (1230179672991448251994043319816098078325142601 : Int) * 1099511627776 ≤ (807875876514 : Int) * 1674263205561336736887352070885957761600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229624824737741920649232118838366049567514624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082F04LogArgument / pow2z q11EdgeS003G024082F04LogK)) = N3.frac (807875876514) 1099511627776 := root129_rup_cert (807875876514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F04LogUp = N3.frac (403937938257) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (807875876514 : Int) * 549755813888 = (403937938257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082F04LogArgument / pow2z q11EdgeS003G024082F04LogK)) = q11EdgeS003G024082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F04LogY_exact : logCoordinate q11EdgeS003G024082F04LogDown = q11EdgeS003G024082F04LogY := by
  have hBridge1 : q11EdgeS003G024082F04LogDown = N3.frac (807875876513) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((807875876513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-291635751263 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082F04LogDown - (1 : Rat)) = N3.frac (-291635751263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((807875876513 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1907387504289 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082F04LogDown + (1 : Rat)) = N3.frac (1907387504289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-291635751263 : Int) * 1099511627776 * (1907387504289 : Int) = (-291635751263 : Int) * 1099511627776 * (1907387504289 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082F04LogDown - (1 : Rat)) / (q11EdgeS003G024082F04LogDown + (1 : Rat))) = N3.frac (-291635751263) (1907387504289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082F04LogDown = ((q11EdgeS003G024082F04LogDown - (1 : Rat)) / (q11EdgeS003G024082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082F04LogDown = N3.frac (-291635751263) (1907387504289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt23 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-291635751263 : Int) * 1907387504289 = (-291635751263 : Int) * 1907387504289 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082F04LogDown = q11EdgeS003G024082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082F04LogH0 : Rat := ((247325632246847022357019126249202865980712138329578945095757418959338219560581726835996962892070024762070091067638965266897932 : Rat) / 245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385)
def q11EdgeS003G024082F04LogH1 : Rat := ((22803551141213259271878282532976199705978205126627062275843834929486956015245921449735854309960001163 : Rat) / 67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185)
def q11EdgeS003G024082F04LogH2 : Rat := ((3770931413562420495534251640095581989978866492768808788627474591320365157472 : Rat) / 18539342527004866909113177038129967132996501545797527328700487790941007217985)
def q11EdgeS003G024082F04LogH3 : Rat := ((148293619382598562415127827934603283147178322337975 : Rat) / 1019169592520765237377634239344679874728554000330957)
def q11EdgeS003G024082F04LogH4 : Rat := ((4531651189936514398023028 : Rat) / 40019398006696019927350731)
def q11EdgeS003G024082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F04LogP1 : Rat := ((85051411414734406095169 : Rat) / 3638127091517819993395521)
def q11EdgeS003G024082F04LogP2 : Rat := ((7233742583638414029286875066030553378285138561 : Rat) / 13235968734035912173735509601878959412059142861441)
def q11EdgeS003G024082F04LogP3 : Rat := ((615240016549314561263655057307259692793562741297001545182048117711809 : Rat) / 48154136433778875088605654644493421124666237781292278775845422833613005761)
def q11EdgeS003G024082F04LogP4 : Rat := ((52327031766343757387881727049082604477642139191693273325927622229936674828554522114969150721 : Rat) / 175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481)
def q11EdgeS003G024082F04LogP5 : Rat := ((4450487906871179319218635484883750479181104785813907639347761746289574568497133328945385465017017078757905830966849 : Rat) / 637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601)
def q11EdgeS003G024082F04LogP6 : Rat := ((378520277963600855223514722568680585810781641068618137271681028918632303046413889372929601730859170616727765699577792652222665733978052481 : Rat) / 2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121)
theorem q11EdgeS003G024082F04LogH6_exact : hsum (q11EdgeS003G024082F04LogY ^ 2) 6 0 = q11EdgeS003G024082F04LogH6 := by
  have hBridge1 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt2 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge6 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge8 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082F04LogH5_exact : hsum (q11EdgeS003G024082F04LogY ^ 2) 5 1 = q11EdgeS003G024082F04LogH5 := by
  have hBridge1 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt2 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge6 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge8 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85051411414734406095169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3638127091517819993395521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH6)) = q11EdgeS003G024082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 5 0 q11EdgeS003G024082F04LogH6 q11EdgeS003G024082F04LogH5 q11EdgeS003G024082F04LogH6_exact hBridge32
theorem q11EdgeS003G024082F04LogH4_exact : hsum (q11EdgeS003G024082F04LogY ^ 2) 4 2 = q11EdgeS003G024082F04LogH4 := by
  have hBridge1 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt2 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge6 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge8 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogH4 = N3.frac (4531651189936514398023028) (40019398006696019927350731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40019398006696019927350731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85051411414734406095169 : Int) * (1 : Int) * (40019398006696019927350731 : Int) = (85051411414734406095169 : Int) * 3638127091517819993395521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH5) = N3.frac (85051411414734406095169) (40019398006696019927350731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40019398006696019927350731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40019398006696019927350731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40019398006696019927350731 + (85051411414734406095169 : Int) * 9) * (40019398006696019927350731 : Int) = (4531651189936514398023028 : Int) * 9 * 40019398006696019927350731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH5)) = N3.frac (4531651189936514398023028) (40019398006696019927350731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40019398006696019927350731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40019398006696019927350731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4531651189936514398023028 : Int) * 40019398006696019927350731 = (4531651189936514398023028 : Int) * 40019398006696019927350731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH5)) = q11EdgeS003G024082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 4 1 q11EdgeS003G024082F04LogH5 q11EdgeS003G024082F04LogH4 q11EdgeS003G024082F04LogH5_exact hBridge32
theorem q11EdgeS003G024082F04LogH3_exact : hsum (q11EdgeS003G024082F04LogY ^ 2) 3 3 = q11EdgeS003G024082F04LogH3 := by
  have hBridge1 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt2 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge6 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge8 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogH3 = N3.frac (148293619382598562415127827934603283147178322337975) (1019169592520765237377634239344679874728554000330957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F04LogH4 = N3.frac (4531651189936514398023028) (40019398006696019927350731) := rfl
  have hInt19 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40019398006696019927350731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145595656074395033911090605620668553532650571475851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85051411414734406095169 : Int) * (4531651189936514398023028 : Int) * (145595656074395033911090605620668553532650571475851 : Int) = (385423329743361214862460330562104230646821551732 : Int) * 3638127091517819993395521 * 40019398006696019927350731 := rfl
  have hBridge23 : ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH4) = N3.frac (385423329743361214862460330562104230646821551732) (145595656074395033911090605620668553532650571475851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145595656074395033911090605620668553532650571475851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1019169592520765237377634239344679874728554000330957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145595656074395033911090605620668553532650571475851 + (385423329743361214862460330562104230646821551732 : Int) * 7) * (1019169592520765237377634239344679874728554000330957 : Int) = (148293619382598562415127827934603283147178322337975 : Int) * 7 * 145595656074395033911090605620668553532650571475851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH4)) = N3.frac (148293619382598562415127827934603283147178322337975) (1019169592520765237377634239344679874728554000330957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1019169592520765237377634239344679874728554000330957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1019169592520765237377634239344679874728554000330957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148293619382598562415127827934603283147178322337975 : Int) * 1019169592520765237377634239344679874728554000330957 = (148293619382598562415127827934603283147178322337975 : Int) * 1019169592520765237377634239344679874728554000330957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH4)) = q11EdgeS003G024082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 3 2 q11EdgeS003G024082F04LogH4 q11EdgeS003G024082F04LogH3 q11EdgeS003G024082F04LogH4_exact hBridge32
theorem q11EdgeS003G024082F04LogH2_exact : hsum (q11EdgeS003G024082F04LogY ^ 2) 2 4 = q11EdgeS003G024082F04LogH2 := by
  have hBridge1 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt2 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge6 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge8 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogH2 = N3.frac (3770931413562420495534251640095581989978866492768808788627474591320365157472) (18539342527004866909113177038129967132996501545797527328700487790941007217985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F04LogH3 = N3.frac (148293619382598562415127827934603283147178322337975) (1019169592520765237377634239344679874728554000330957) := rfl
  have hInt19 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1019169592520765237377634239344679874728554000330957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3707868505400973381822635407625993426599300309159505465740097558188201443597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85051411414734406095169 : Int) * (148293619382598562415127827934603283147178322337975 : Int) * (3707868505400973381822635407625993426599300309159505465740097558188201443597 : Int) = (12612581632289422742323246493917712675913236721860664577475406626432742775 : Int) * 3638127091517819993395521 * 1019169592520765237377634239344679874728554000330957 := rfl
  have hBridge23 : ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH3) = N3.frac (12612581632289422742323246493917712675913236721860664577475406626432742775) (3707868505400973381822635407625993426599300309159505465740097558188201443597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3707868505400973381822635407625993426599300309159505465740097558188201443597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18539342527004866909113177038129967132996501545797527328700487790941007217985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3707868505400973381822635407625993426599300309159505465740097558188201443597 + (12612581632289422742323246493917712675913236721860664577475406626432742775 : Int) * 5) * (18539342527004866909113177038129967132996501545797527328700487790941007217985 : Int) = (3770931413562420495534251640095581989978866492768808788627474591320365157472 : Int) * 5 * 3707868505400973381822635407625993426599300309159505465740097558188201443597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH3)) = N3.frac (3770931413562420495534251640095581989978866492768808788627474591320365157472) (18539342527004866909113177038129967132996501545797527328700487790941007217985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18539342527004866909113177038129967132996501545797527328700487790941007217985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18539342527004866909113177038129967132996501545797527328700487790941007217985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3770931413562420495534251640095581989978866492768808788627474591320365157472 : Int) * 18539342527004866909113177038129967132996501545797527328700487790941007217985 = (3770931413562420495534251640095581989978866492768808788627474591320365157472 : Int) * 18539342527004866909113177038129967132996501545797527328700487790941007217985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH3)) = q11EdgeS003G024082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 2 3 q11EdgeS003G024082F04LogH3 q11EdgeS003G024082F04LogH2 q11EdgeS003G024082F04LogH3_exact hBridge32
theorem q11EdgeS003G024082F04LogH1_exact : hsum (q11EdgeS003G024082F04LogY ^ 2) 1 5 = q11EdgeS003G024082F04LogH1 := by
  have hBridge1 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt2 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge6 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge8 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogH1 = N3.frac (22803551141213259271878282532976199705978205126627062275843834929486956015245921449735854309960001163) (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F04LogH2 = N3.frac (3770931413562420495534251640095581989978866492768808788627474591320365157472) (18539342527004866909113177038129967132996501545797527328700487790941007217985) := rfl
  have hInt19 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18539342527004866909113177038129967132996501545797527328700487790941007217985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85051411414734406095169 : Int) * (3770931413562420495534251640095581989978866492768808788627474591320365157472 : Int) * (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 : Int) = (320723039071643399949933880654138925862956629565048074098041420887755403194463321660614213303452768 : Int) * 3638127091517819993395521 * 18539342527004866909113177038129967132996501545797527328700487790941007217985 := rfl
  have hBridge23 : ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH2) = N3.frac (320723039071643399949933880654138925862956629565048074098041420887755403194463321660614213303452768) (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 + (320723039071643399949933880654138925862956629565048074098041420887755403194463321660614213303452768 : Int) * 3) * (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 : Int) = (22803551141213259271878282532976199705978205126627062275843834929486956015245921449735854309960001163 : Int) * 3 * 67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH2)) = N3.frac (22803551141213259271878282532976199705978205126627062275843834929486956015245921449735854309960001163) (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22803551141213259271878282532976199705978205126627062275843834929486956015245921449735854309960001163 : Int) * 67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 = (22803551141213259271878282532976199705978205126627062275843834929486956015245921449735854309960001163 : Int) * 67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH2)) = q11EdgeS003G024082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 1 4 q11EdgeS003G024082F04LogH2 q11EdgeS003G024082F04LogH1 q11EdgeS003G024082F04LogH2_exact hBridge32
theorem q11EdgeS003G024082F04LogH0_exact : hsum (q11EdgeS003G024082F04LogY ^ 2) 0 6 = q11EdgeS003G024082F04LogH0 := by
  have hBridge1 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt2 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge6 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge8 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F04LogH0 = N3.frac (247325632246847022357019126249202865980712138329578945095757418959338219560581726835996962892070024762070091067638965266897932) (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F04LogH1 = N3.frac (22803551141213259271878282532976199705978205126627062275843834929486956015245921449735854309960001163) (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185) := rfl
  have hInt19 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85051411414734406095169 : Int) * (22803551141213259271878282532976199705978205126627062275843834929486956015245921449735854309960001163 : Int) * (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 : Int) = (1939474209828265192393974911690836496670675348844122819301458636597023033164209645430688279746326945068503477920697528681547 : Int) * 3638127091517819993395521 * 67448484306424847615785045956966182340345745491186042605237380525797601836154374384225720289969645185 := rfl
  have hBridge23 : ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH1) = N3.frac (1939474209828265192393974911690836496670675348844122819301458636597023033164209645430688279746326945068503477920697528681547) (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 + (1939474209828265192393974911690836496670675348844122819301458636597023033164209645430688279746326945068503477920697528681547 : Int) * 1) * (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 : Int) = (247325632246847022357019126249202865980712138329578945095757418959338219560581726835996962892070024762070091067638965266897932 : Int) * 1 * 245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH1)) = N3.frac (247325632246847022357019126249202865980712138329578945095757418959338219560581726835996962892070024762070091067638965266897932) (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247325632246847022357019126249202865980712138329578945095757418959338219560581726835996962892070024762070091067638965266897932 : Int) * 245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 = (247325632246847022357019126249202865980712138329578945095757418959338219560581726835996962892070024762070091067638965266897932 : Int) * 245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F04LogY ^ 2) * q11EdgeS003G024082F04LogH1)) = q11EdgeS003G024082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 0 5 q11EdgeS003G024082F04LogH1 q11EdgeS003G024082F04LogH0 q11EdgeS003G024082F04LogH1_exact hBridge32
theorem q11EdgeS003G024082F04LogP0_exact : (q11EdgeS003G024082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F04LogP0 := by
  have hBridge1 : q11EdgeS003G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082F04LogP1_exact : (q11EdgeS003G024082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F04LogP1 := by
  have hBridge1 : q11EdgeS003G024082F04LogP1 = N3.frac (85051411414734406095169) (3638127091517819993395521) := rfl
  have hBridge2 : q11EdgeS003G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt4 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge8 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge10 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (85051411414734406095169 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1 * 3638127091517819993395521 := rfl
  have hBridge15 : (q11EdgeS003G024082F04LogP0 * (q11EdgeS003G024082F04LogY ^ 2)) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85051411414734406095169 : Int) * 3638127091517819993395521 = (85051411414734406095169 : Int) * 3638127091517819993395521 := rfl
  have hBridge19 : (q11EdgeS003G024082F04LogP0 * (q11EdgeS003G024082F04LogY ^ 2)) = q11EdgeS003G024082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 0 q11EdgeS003G024082F04LogP0 q11EdgeS003G024082F04LogP1 q11EdgeS003G024082F04LogP0_exact hBridge19
theorem q11EdgeS003G024082F04LogP2_exact : (q11EdgeS003G024082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F04LogP2 := by
  have hBridge1 : q11EdgeS003G024082F04LogP2 = N3.frac (7233742583638414029286875066030553378285138561) (13235968734035912173735509601878959412059142861441) := rfl
  have hBridge2 : q11EdgeS003G024082F04LogP1 = N3.frac (85051411414734406095169) (3638127091517819993395521) := rfl
  have hBridge3 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt4 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge8 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge10 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge9.trans hBridge8
  have hInt11 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13235968734035912173735509601878959412059142861441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85051411414734406095169 : Int) * (85051411414734406095169 : Int) * (13235968734035912173735509601878959412059142861441 : Int) = (7233742583638414029286875066030553378285138561 : Int) * 3638127091517819993395521 * 3638127091517819993395521 := rfl
  have hBridge15 : (q11EdgeS003G024082F04LogP1 * (q11EdgeS003G024082F04LogY ^ 2)) = N3.frac (7233742583638414029286875066030553378285138561) (13235968734035912173735509601878959412059142861441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13235968734035912173735509601878959412059142861441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13235968734035912173735509601878959412059142861441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7233742583638414029286875066030553378285138561 : Int) * 13235968734035912173735509601878959412059142861441 = (7233742583638414029286875066030553378285138561 : Int) * 13235968734035912173735509601878959412059142861441 := rfl
  have hBridge19 : (q11EdgeS003G024082F04LogP1 * (q11EdgeS003G024082F04LogY ^ 2)) = q11EdgeS003G024082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 1 q11EdgeS003G024082F04LogP1 q11EdgeS003G024082F04LogP2 q11EdgeS003G024082F04LogP1_exact hBridge19
theorem q11EdgeS003G024082F04LogP3_exact : (q11EdgeS003G024082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F04LogP3 := by
  have hBridge1 : q11EdgeS003G024082F04LogP3 = N3.frac (615240016549314561263655057307259692793562741297001545182048117711809) (48154136433778875088605654644493421124666237781292278775845422833613005761) := rfl
  have hBridge2 : q11EdgeS003G024082F04LogP2 = N3.frac (7233742583638414029286875066030553378285138561) (13235968734035912173735509601878959412059142861441) := rfl
  have hBridge3 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt4 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge8 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge10 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge9.trans hBridge8
  have hInt11 : (13235968734035912173735509601878959412059142861441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48154136433778875088605654644493421124666237781292278775845422833613005761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7233742583638414029286875066030553378285138561 : Int) * (85051411414734406095169 : Int) * (48154136433778875088605654644493421124666237781292278775845422833613005761 : Int) = (615240016549314561263655057307259692793562741297001545182048117711809 : Int) * 13235968734035912173735509601878959412059142861441 * 3638127091517819993395521 := rfl
  have hBridge15 : (q11EdgeS003G024082F04LogP2 * (q11EdgeS003G024082F04LogY ^ 2)) = N3.frac (615240016549314561263655057307259692793562741297001545182048117711809) (48154136433778875088605654644493421124666237781292278775845422833613005761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48154136433778875088605654644493421124666237781292278775845422833613005761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48154136433778875088605654644493421124666237781292278775845422833613005761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (615240016549314561263655057307259692793562741297001545182048117711809 : Int) * 48154136433778875088605654644493421124666237781292278775845422833613005761 = (615240016549314561263655057307259692793562741297001545182048117711809 : Int) * 48154136433778875088605654644493421124666237781292278775845422833613005761 := rfl
  have hBridge19 : (q11EdgeS003G024082F04LogP2 * (q11EdgeS003G024082F04LogY ^ 2)) = q11EdgeS003G024082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 2 q11EdgeS003G024082F04LogP2 q11EdgeS003G024082F04LogP3 q11EdgeS003G024082F04LogP2_exact hBridge19
theorem q11EdgeS003G024082F04LogP4_exact : (q11EdgeS003G024082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F04LogP4 := by
  have hBridge1 : q11EdgeS003G024082F04LogP4 = N3.frac (52327031766343757387881727049082604477642139191693273325927622229936674828554522114969150721) (175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481) := rfl
  have hBridge2 : q11EdgeS003G024082F04LogP3 = N3.frac (615240016549314561263655057307259692793562741297001545182048117711809) (48154136433778875088605654644493421124666237781292278775845422833613005761) := rfl
  have hBridge3 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt4 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge8 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge10 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge9.trans hBridge8
  have hInt11 : (48154136433778875088605654644493421124666237781292278775845422833613005761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (615240016549314561263655057307259692793562741297001545182048117711809 : Int) * (85051411414734406095169 : Int) * (175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481 : Int) = (52327031766343757387881727049082604477642139191693273325927622229936674828554522114969150721 : Int) * 48154136433778875088605654644493421124666237781292278775845422833613005761 * 3638127091517819993395521 := rfl
  have hBridge15 : (q11EdgeS003G024082F04LogP3 * (q11EdgeS003G024082F04LogY ^ 2)) = N3.frac (52327031766343757387881727049082604477642139191693273325927622229936674828554522114969150721) (175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52327031766343757387881727049082604477642139191693273325927622229936674828554522114969150721 : Int) * 175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481 = (52327031766343757387881727049082604477642139191693273325927622229936674828554522114969150721 : Int) * 175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481 := rfl
  have hBridge19 : (q11EdgeS003G024082F04LogP3 * (q11EdgeS003G024082F04LogY ^ 2)) = q11EdgeS003G024082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 3 q11EdgeS003G024082F04LogP3 q11EdgeS003G024082F04LogP4 q11EdgeS003G024082F04LogP3_exact hBridge19
theorem q11EdgeS003G024082F04LogP5_exact : (q11EdgeS003G024082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F04LogP5 := by
  have hBridge1 : q11EdgeS003G024082F04LogP5 = N3.frac (4450487906871179319218635484883750479181104785813907639347761746289574568497133328945385465017017078757905830966849) (637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601) := rfl
  have hBridge2 : q11EdgeS003G024082F04LogP4 = N3.frac (52327031766343757387881727049082604477642139191693273325927622229936674828554522114969150721) (175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481) := rfl
  have hBridge3 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt4 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge8 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge10 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge9.trans hBridge8
  have hInt11 : (175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52327031766343757387881727049082604477642139191693273325927622229936674828554522114969150721 : Int) * (85051411414734406095169 : Int) * (637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601 : Int) = (4450487906871179319218635484883750479181104785813907639347761746289574568497133328945385465017017078757905830966849 : Int) * 175190868328376227573467651836275798286612325951132578195421767599474290483517855543443429324596481 * 3638127091517819993395521 := rfl
  have hBridge15 : (q11EdgeS003G024082F04LogP4 * (q11EdgeS003G024082F04LogY ^ 2)) = N3.frac (4450487906871179319218635484883750479181104785813907639347761746289574568497133328945385465017017078757905830966849) (637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4450487906871179319218635484883750479181104785813907639347761746289574568497133328945385465017017078757905830966849 : Int) * 637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601 = (4450487906871179319218635484883750479181104785813907639347761746289574568497133328945385465017017078757905830966849 : Int) * 637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601 := rfl
  have hBridge19 : (q11EdgeS003G024082F04LogP4 * (q11EdgeS003G024082F04LogY ^ 2)) = q11EdgeS003G024082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 4 q11EdgeS003G024082F04LogP4 q11EdgeS003G024082F04LogP5 q11EdgeS003G024082F04LogP4_exact hBridge19
theorem q11EdgeS003G024082F04LogP6_exact : (q11EdgeS003G024082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F04LogP6 := by
  have hBridge1 : q11EdgeS003G024082F04LogP6 = N3.frac (378520277963600855223514722568680585810781641068618137271681028918632303046413889372929601730859170616727765699577792652222665733978052481) (2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121) := rfl
  have hBridge2 : q11EdgeS003G024082F04LogP5 = N3.frac (4450487906871179319218635484883750479181104785813907639347761746289574568497133328945385465017017078757905830966849) (637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601) := rfl
  have hBridge3 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hInt4 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge8 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge10 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge9.trans hBridge8
  have hInt11 : (637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4450487906871179319218635484883750479181104785813907639347761746289574568497133328945385465017017078757905830966849 : Int) * (85051411414734406095169 : Int) * (2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121 : Int) = (378520277963600855223514722568680585810781641068618137271681028918632303046413889372929601730859170616727765699577792652222665733978052481 : Int) * 637366644251996771856169224253277998659847955794116421497288208630496614356928616079392921070970643680523604129138357761601 * 3638127091517819993395521 := rfl
  have hBridge15 : (q11EdgeS003G024082F04LogP5 * (q11EdgeS003G024082F04LogY ^ 2)) = N3.frac (378520277963600855223514722568680585810781641068618137271681028918632303046413889372929601730859170616727765699577792652222665733978052481) (2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (378520277963600855223514722568680585810781641068618137271681028918632303046413889372929601730859170616727765699577792652222665733978052481 : Int) * 2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121 = (378520277963600855223514722568680585810781641068618137271681028918632303046413889372929601730859170616727765699577792652222665733978052481 : Int) * 2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121 := rfl
  have hBridge19 : (q11EdgeS003G024082F04LogP5 * (q11EdgeS003G024082F04LogY ^ 2)) = q11EdgeS003G024082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04LogY ^ 2) 5 q11EdgeS003G024082F04LogP5 q11EdgeS003G024082F04LogP6 q11EdgeS003G024082F04LogP5_exact hBridge19
def q11EdgeS003G024082F04LogPositive : QI := ⟨((4233856578711 : Rat) / 1099511627776), ((2116928289413 : Rat) / 549755813888)⟩
theorem q11EdgeS003G024082F04LogPositive_exact : logPos q11EdgeS003G024082F04LogArgument q11EdgeS003G024082F04LogK = q11EdgeS003G024082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082F04LogArgument q11EdgeS003G024082F04LogK q11EdgeS003G024082F04LogDown q11EdgeS003G024082F04LogUp q11EdgeS003G024082F04LogY q11EdgeS003G024082F04LogH0 q11EdgeS003G024082F04LogP6 q11EdgeS003G024082F04LogPositive
    q11EdgeS003G024082F04LogDown_exact q11EdgeS003G024082F04LogUp_exact q11EdgeS003G024082F04LogY_exact q11EdgeS003G024082F04LogH0_exact q11EdgeS003G024082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F04LogDown = N3.frac (807875876513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082F04LogUp = N3.frac (403937938257) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G024082F04LogY = N3.frac (-291635751263) (1907387504289) := rfl
  have hBridge7 : q11EdgeS003G024082F04LogH0 = N3.frac (247325632246847022357019126249202865980712138329578945095757418959338219560581726835996962892070024762070091067638965266897932) (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385) := rfl
  have hBridge8 : q11EdgeS003G024082F04LogP6 = N3.frac (378520277963600855223514722568680585810781641068618137271681028918632303046413889372929601730859170616727765699577792652222665733978052481) (2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (807875876513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 807875876512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1907387504289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907387504288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-291635751263 : Int) * 1 < (0 : Int) * 1907387504289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291635751262 rfl
  have hBridge16 : q11EdgeS003G024082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082F04LogY) = N3.frac (291635751263) (1907387504289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-291635751263) (1907387504289))
  have hInt18 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-291635751263 : Int) * (247325632246847022357019126249202865980712138329578945095757418959338219560581726835996962892070024762070091067638965266897932 : Int) * (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 : Int) = (-72128996566905690028123829884946121175177689729489933547468244352212441310859093647125822264615174856689323835573715383263741704361088116 : Int) * 1907387504289 * 245386158037018757164625151337512029484041462980734822276455960322741196527417517190566274612323697817001587589718267738216385 := rfl
  have hBridge22 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0) = N3.frac (-72128996566905690028123829884946121175177689729489933547468244352212441310859093647125822264615174856689323835573715383263741704361088116) (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-72128996566905690028123829884946121175177689729489933547468244352212441310859093647125822264615174856689323835573715383263741704361088116 : Int) * (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 : Int) = (-144257993133811380056247659769892242350355379458979867094936488704424882621718187294251644529230349713378647671147430766527483408722176232 : Int) * 1 * 468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) = N3.frac (-144257993133811380056247659769892242350355379458979867094936488704424882621718187294251644529230349713378647671147430766527483408722176232) (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4422889924814461887523933344467407253727338704493379178739586443336469624631729500844598848127427412199500494239670649407929984067992749892943365275534689639969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (291635751263 : Int) * (378520277963600855223514722568680585810781641068618137271681028918632303046413889372929601730859170616727765699577792652222665733978052481 : Int) * (4422889924814461887523933344467407253727338704493379178739586443336469624631729500844598848127427412199500494239670649407929984067992749892943365275534689639969 : Int) = (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503 : Int) * 1907387504289 * 2318820855682990078051569961376083092389626293154522616615574412998025292334776767710148719868720725433378011995943328745380289573595657889019189121 := rfl
  have hBridge32 : ((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) = N3.frac (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503) (4422889924814461887523933344467407253727338704493379178739586443336469624631729500844598848127427412199500494239670649407929984067992749892943365275534689639969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1907387504289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-291635751263 : Int) * (-291635751263 : Int) * (3638127091517819993395521 : Int) = (85051411414734406095169 : Int) * 1907387504289 * 1907387504289 := rfl
  have hBridge37 : (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) = N3.frac (85051411414734406095169) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082F04LogY ^ 2) = (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogY) := pow_two q11EdgeS003G024082F04LogY
  have hBridge39 : (q11EdgeS003G024082F04LogY ^ 2) = N3.frac (85051411414734406095169) (3638127091517819993395521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3638127091517819993395521 - (85051411414734406095169 : Int) * 1) * (3638127091517819993395521 : Int) = (3553075680103085587300352 : Int) * 1 * 3638127091517819993395521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2)) = N3.frac (3553075680103085587300352) (3638127091517819993395521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4422889924814461887523933344467407253727338704493379178739586443336469624631729500844598848127427412199500494239670649407929984067992749892943365275534689639969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3638127091517819993395521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4319492483995389286079779891262233582461885917620748410345170295036149590715752845289189904264365317084060924655515884035524404416193984191610131947220556054528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3553075680103085587300352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503 : Int) * 3638127091517819993395521 * (4319492483995389286079779891262233582461885917620748410345170295036149590715752845289189904264365317084060924655515884035524404416193984191610131947220556054528 : Int) = (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503 : Int) * 4422889924814461887523933344467407253727338704493379178739586443336469624631729500844598848127427412199500494239670649407929984067992749892943365275534689639969 * (3553075680103085587300352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))) = N3.frac (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503) (4319492483995389286079779891262233582461885917620748410345170295036149590715752845289189904264365317084060924655515884035524404416193984191610131947220556054528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4319492483995389286079779891262233582461885917620748410345170295036149590715752845289189904264365317084060924655515884035524404416193984191610131947220556054528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503 : Int) * (2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264 : Int) = (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503 : Int) * 1 * 4319492483995389286079779891262233582461885917620748410345170295036149590715752845289189904264365317084060924655515884035524404416193984191610131947220556054528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2)))) = N3.frac (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503) (2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G024082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G024082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G024082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((403937938257 : Int) * 1099511627776 - (807875876513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G024082F04LogUp - q11EdgeS003G024082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (807875876513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (807875876513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (807875876513 : Int) = (1 : Int) * 1099511627776 * (807875876513 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082F04LogUp - q11EdgeS003G024082F04LogDown) / q11EdgeS003G024082F04LogDown) = N3.frac (1) (807875876513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (831502303169112437570357629067979964623913039141994068991445281794458796212782422718169056570890323538681727996186807676838447850117341956884950399839957040496640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-144257993133811380056247659769892242350355379458979867094936488704424882621718187294251644529230349713378647671147430766527483408722176232 : Int) * 2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264 - (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503 : Int) * 468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265) * (831502303169112437570357629067979964623913039141994068991445281794458796212782422718169056570890323538681727996186807676838447850117341956884950399839957040496640 : Int) = (-256279783574611727633424655084696630932930131721436064170044223925757224100179413609353238605252946193113723684858505137346747144270287862613901863512124902715487 : Int) * 468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 * 2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) = N3.frac (-256279783574611727633424655084696630932930131721436064170044223925757224100179413609353238605252946193113723684858505137346747144270287862613901863512124902715487) (831502303169112437570357629067979964623913039141994068991445281794458796212782422718169056570890323538681727996186807676838447850117341956884950399839957040496640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (831502303169112437570357629067979964623913039141994068991445281794458796212782422718169056570890323538681727996186807676838447850117341956884950399839957040496640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (79298239056502574688945544153974529707328132547568709277290847949453239079740755340401559502686531404369519042605095641788334641467794604958052673324580864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-256279783574611727633424655084696630932930131721436064170044223925757224100179413609353238605252946193113723684858505137346747144270287862613901863512124902715487 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 831502303169112437570357629067979964623913039141994068991445281794458796212782422718169056570890323538681727996186807676838447850117341956884950399839957040496640) * (79298239056502574688945544153974529707328132547568709277290847949453239079740755340401559502686531404369519042605095641788334641467794604958052673324580864000000000000000000000 : Int) = (305351360211373830239234239501058903085266084467748927236253588698750642954718342762297674951889993316979255260264910234043607906102157151316151499925112351568923908879897318353 : Int) * 831502303169112437570357629067979964623913039141994068991445281794458796212782422718169056570890323538681727996186807676838447850117341956884950399839957040496640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) + ((q11EdgeS003G024082F04LogK : Rat) * L2.lo)) = N3.frac (305351360211373830239234239501058903085266084467748927236253588698750642954718342762297674951889993316979255260264910234043607906102157151316151499925112351568923908879897318353) (79298239056502574688945544153974529707328132547568709277290847949453239079740755340401559502686531404369519042605095641788334641467794604958052673324580864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-144257993133811380056247659769892242350355379458979867094936488704424882621718187294251644529230349713378647671147430766527483408722176232 : Int) * 2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264 + (110390045632194319181779013899658183757610241858294464596494358003590160197400798185312096375990499353262496984547812322042198408085216640850076033503 : Int) * 468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265) * (277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880 : Int) = (-85426594496537130832211676438242263410064443409358725979719162062152189479138330085784874667520877327867013060948794153081643885432598362796095016685855452306059 : Int) * 468046491565295346502114905325856000224081230428220175549205295763812137815676571476414961347452318982182455585903561577828855373397575265 * 2159746241997694643039889945631116791230942958810374205172585147518074795357876422644594952132182658542030462327757942017762202208096992095805065973610278027264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) = N3.frac (-85426594496537130832211676438242263410064443409358725979719162062152189479138330085784874667520877327867013060948794153081643885432598362796095016685855452306059) (277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (807875876513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-85426594496537130832211676438242263410064443409358725979719162062152189479138330085784874667520877327867013060948794153081643885432598362796095016685855452306059 : Int) * 807875876513 + (1 : Int) * 277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880) * (277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880 : Int) = (-85426594496194049125667807277827104538476827367687421863437707857655768686119351018528354006084357444037694779912363876226786786239135392340396848507701035932299 : Int) * 277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880 * 807875876513 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) + ((q11EdgeS003G024082F04LogUp - q11EdgeS003G024082F04LogDown) / q11EdgeS003G024082F04LogDown)) = N3.frac (-85426594496194049125667807277827104538476827367687421863437707857655768686119351018528354006084357444037694779912363876226786786239135392340396848507701035932299) (277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (26432746352167524896315181384658176569109377515856236425763615983151079693246918446800519834228843801456506347535031880596111547155931534986017557774860288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-85426594496194049125667807277827104538476827367687421863437707857655768686119351018528354006084357444037694779912363876226786786239135392340396848507701035932299 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880) * (26432746352167524896315181384658176569109377515856236425763615983151079693246918446800519834228843801456506347535031880596111547155931534986017557774860288000000000000000000000 : Int) = (101783786739859416784628647685395984508459774438900142339842891973541686513412394270824603953927567314172046957728771864116146697712572666887874309442662300689928031577285507429 : Int) * 277167434389704145856785876355993321541304346380664689663815093931486265404260807572723018856963441179560575998728935892279482616705780652294983466613319013498880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) + ((q11EdgeS003G024082F04LogUp - q11EdgeS003G024082F04LogDown) / q11EdgeS003G024082F04LogDown)) + ((q11EdgeS003G024082F04LogK : Rat) * L2.hi)) = N3.frac (101783786739859416784628647685395984508459774438900142339842891973541686513412394270824603953927567314172046957728771864116146697712572666887874309442662300689928031577285507429) (26432746352167524896315181384658176569109377515856236425763615983151079693246918446800519834228843801456506347535031880596111547155931534986017557774860288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (79298239056502574688945544153974529707328132547568709277290847949453239079740755340401559502686531404369519042605095641788334641467794604958052673324580864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4233856578711 : Int) * 79298239056502574688945544153974529707328132547568709277290847949453239079740755340401559502686531404369519042605095641788334641467794604958052673324580864000000000000000000000 ≤ (305351360211373830239234239501058903085266084467748927236253588698750642954718342762297674951889993316979255260264910234043607906102157151316151499925112351568923908879897318353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52372025686603569627923267634421642330553638062129323940716459440634791835575919279420574834032520701507505810913152651086079350416187331546952900130328205220601386044309372928 rfl
  have hInt115 : (305351360211373830239234239501058903085266084467748927236253588698750642954718342762297674951889993316979255260264910234043607906102157151316151499925112351568923908879897318353 : Int) * 1099511627776 < ((4233856578711 : Int)+1) * 79298239056502574688945544153974529707328132547568709277290847949453239079740755340401559502686531404369519042605095641788334641467794604958052673324580864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26926213369899005061022276519552887376774494485439385336574388508818447244164836060980984668654010702862013231691942990702255291051607273411099773194252658779398613955690627071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) + ((q11EdgeS003G024082F04LogK : Rat) * L2.lo))) = N3.frac (4233856578711) 1099511627776 := root129_rdn_cert (4233856578711 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26432746352167524896315181384658176569109377515856236425763615983151079693246918446800519834228843801456506347535031880596111547155931534986017557774860288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4233856578826 : Int)-1) * 26432746352167524896315181384658176569109377515856236425763615983151079693246918446800519834228843801456506347535031880596111547155931534986017557774860288000000000000000000000 < (101783786739859416784628647685395984508459774438900142339842891973541686513412394270824603953927567314172046957728771864116146697712572666887874309442662300689928031577285507429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11076029488053726093159879078480569424430215074866279347025748999039089943225206593736496635168227598704066405735602487067841228741006679741795026617736247832717020753930747903 rfl
  have hInt119 : (101783786739859416784628647685395984508459774438900142339842891973541686513412394270824603953927567314172046957728771864116146697712572666887874309442662300689928031577285507429 : Int) * 1099511627776 ≤ (4233856578826 : Int) * 26432746352167524896315181384658176569109377515856236425763615983151079693246918446800519834228843801456506347535031880596111547155931534986017557774860288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15356716864113798803155302306177607144679162440989957078737866984111989750021711853064023199060616202752439941799429393528270318414924855244222531157124040167282979246069252096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) + ((q11EdgeS003G024082F04LogUp - q11EdgeS003G024082F04LogDown) / q11EdgeS003G024082F04LogDown)) + ((q11EdgeS003G024082F04LogK : Rat) * L2.hi))) = N3.frac (4233856578826) 1099511627776 := root129_rup_cert (4233856578826 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082F04LogPositive.lo = N3.frac (4233856578711) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G024082F04LogPositive.hi = N3.frac (2116928289413) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4233856578711 : Int) * 1099511627776 = (4233856578711 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) + ((q11EdgeS003G024082F04LogK : Rat) * L2.lo))) = q11EdgeS003G024082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4233856578826 : Int) * 549755813888 = (2116928289413 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082F04LogY * q11EdgeS003G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F04LogY) * q11EdgeS003G024082F04LogP6) / ((1 : Rat) - (q11EdgeS003G024082F04LogY ^ 2))))) + ((q11EdgeS003G024082F04LogUp - q11EdgeS003G024082F04LogDown) / q11EdgeS003G024082F04LogDown)) + ((q11EdgeS003G024082F04LogK : Rat) * L2.hi))) = q11EdgeS003G024082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082F04LogValue : QI := ⟨((4233856578711 : Rat) / 1099511627776), ((2116928289413 : Rat) / 549755813888)⟩
theorem q11EdgeS003G024082F04LogValue_exact : logI q11EdgeS003G024082F04LogArgument = q11EdgeS003G024082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082F04LogArgument q11EdgeS003G024082F04LogK q11EdgeS003G024082F04LogPositive q11EdgeS003G024082F04LogValue q11EdgeS003G024082F04LogK_exact q11EdgeS003G024082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F04LogArgument = N3.frac (1230179672991448251994043319816098078325142601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (1230179672991448251994043319816098078325142601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230179672991448251994043319816098078325142600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F04LogPositive.lo = N3.frac (4233856578711) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082F04LogPositive.hi = N3.frac (2116928289413) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G024082F04LogValue.lo = N3.frac (4233856578711) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082F04LogValue.hi = N3.frac (2116928289413) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4233856578711 : Int) * 1099511627776 = (4233856578711 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082F04LogPositive.lo = q11EdgeS003G024082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2116928289413 : Int) * 549755813888 = (2116928289413 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G024082F04LogPositive.hi = q11EdgeS003G024082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082F04AtanMagnitude : Rat := ((35031009867537606726301 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082F04AtanReduced : Rat := ((1734364624850000000000 : Rat) / 35031009867537606726301)
def q11EdgeS003G024082F04AtanRatio : Rat := ((1734364624850000000000 : Rat) / 35031009867537606726301)
def q11EdgeS003G024082F04AtanDown : Rat := ((54436171809 : Rat) / 1099511627776)
def q11EdgeS003G024082F04AtanUp : Rat := ((27218085905 : Rat) / 549755813888)
def q11EdgeS003G024082F04AtanIndex : Nat := 0
theorem q11EdgeS003G024082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082F04AtanArgument = q11EdgeS003G024082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082F04AtanArgument = N3.frac (35031009867537606726301) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (35031009867537606726301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35031009867537606726301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082F04AtanMagnitude = N3.frac (35031009867537606726301) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35031009867537606726301 : Int) * 1734364624850000000000 = (35031009867537606726301 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082F04AtanArgument = q11EdgeS003G024082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082F04AtanMagnitude = q11EdgeS003G024082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G024082F04AtanMagnitude = N3.frac (35031009867537606726301) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (35031009867537606726301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33296645242687606726300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (35031009867537606726301 : Int) = (1734364624850000000000 : Int) * 1 * (35031009867537606726301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082F04AtanMagnitude) = N3.frac (1734364624850000000000) (35031009867537606726301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082F04AtanReduced = N3.frac (1734364624850000000000) (35031009867537606726301) := rfl
  have hInt14 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 35031009867537606726301 = (1734364624850000000000 : Int) * 35031009867537606726301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082F04AtanMagnitude) = q11EdgeS003G024082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082F04AtanIndex_exact : atIdx q11EdgeS003G024082F04AtanReduced = q11EdgeS003G024082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G024082F04AtanReduced = N3.frac (1734364624850000000000) (35031009867537606726301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35031009867537606726301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35031009867537606726300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1734364624850000000000 : Int) * 8 < (1 : Int) * 35031009867537606726301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21156092868737606726300 rfl
  have hBridge13 : q11EdgeS003G024082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G024082F04AtanIndex]
theorem q11EdgeS003G024082F04AtanRatio_exact : (q11EdgeS003G024082F04AtanReduced - (q11EdgeS003G024082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082F04AtanReduced * ((q11EdgeS003G024082F04AtanIndex : Rat) / 4)) = q11EdgeS003G024082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G024082F04AtanReduced = N3.frac (1734364624850000000000) (35031009867537606726301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G024082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G024082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G024082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 1 - (0 : Int) * 35031009867537606726301) * (35031009867537606726301 : Int) = (1734364624850000000000 : Int) * 35031009867537606726301 * 1 := rfl
  have hBridge16 : (q11EdgeS003G024082F04AtanReduced - ((q11EdgeS003G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1734364624850000000000) (35031009867537606726301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35031009867537606726301 * 1 := rfl
  have hBridge22 : (q11EdgeS003G024082F04AtanReduced * ((q11EdgeS003G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082F04AtanReduced * ((q11EdgeS003G024082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1734364624850000000000 : Int) * 1 * (35031009867537606726301 : Int) = (1734364624850000000000 : Int) * 35031009867537606726301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F04AtanReduced - ((q11EdgeS003G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F04AtanReduced * ((q11EdgeS003G024082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1734364624850000000000) (35031009867537606726301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082F04AtanRatio = N3.frac (1734364624850000000000) (35031009867537606726301) := rfl
  have hInt35 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35031009867537606726301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1734364624850000000000 : Int) * 35031009867537606726301 = (1734364624850000000000 : Int) * 35031009867537606726301 := rfl
  have hBridge38 : ((q11EdgeS003G024082F04AtanReduced - ((q11EdgeS003G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F04AtanReduced * ((q11EdgeS003G024082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082F04AtanDown_exact : rdn q11EdgeS003G024082F04AtanRatio = q11EdgeS003G024082F04AtanDown := by
  have hBridge1 : q11EdgeS003G024082F04AtanRatio = N3.frac (1734364624850000000000) (35031009867537606726301) := rfl
  have hInt2 : 0 < (35031009867537606726301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54436171809 : Int) * 35031009867537606726301 ≤ (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33883588312004724951491 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 < ((54436171809 : Int)+1) * 35031009867537606726301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147421555532881774809 rfl
  have hBridge5 : (rdn q11EdgeS003G024082F04AtanRatio) = N3.frac (54436171809) 1099511627776 := root129_rdn_cert (54436171809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54436171809 : Int) * 1099511627776 = (54436171809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082F04AtanRatio) = q11EdgeS003G024082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082F04AtanUp_exact : rup q11EdgeS003G024082F04AtanRatio = q11EdgeS003G024082F04AtanUp := by
  have hBridge1 : q11EdgeS003G024082F04AtanRatio = N3.frac (1734364624850000000000) (35031009867537606726301) := rfl
  have hInt2 : 0 < (35031009867537606726301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54436171810 : Int)-1) * 35031009867537606726301 < (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33883588312004724951490 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 ≤ (54436171810 : Int) * 35031009867537606726301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1147421555532881774810 rfl
  have hBridge5 : (rup q11EdgeS003G024082F04AtanRatio) = N3.frac (54436171810) 1099511627776 := root129_rup_cert (54436171810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F04AtanUp = N3.frac (27218085905) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54436171810 : Int) * 549755813888 = (27218085905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082F04AtanRatio) = q11EdgeS003G024082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082F04AtanH0 : Rat := ((993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G024082F04AtanH1 : Rat := ((821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G024082F04AtanH2 : Rat := ((135809479722655688382192882773570126727291117900413799684158641498325029277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G024082F04AtanH3 : Rat := ((16045930004858625938156313925823541664801717513095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G024082F04AtanH4 : Rat := ((13271514344549950224775607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G024082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F04AtanP1 : Rat := ((2963296801218966332481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G024082F04AtanP2 : Rat := ((8781127932114558066183245641322179835615361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G024082F04AtanP3 : Rat := ((26021088312329586461391150407627469884995151620085188061956840641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G024082F04AtanP4 : Rat := ((77108207760162494693608329413390538419877605945535068334196674758259943036269539160321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G024082F04AtanP5 : Rat := ((228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G024082F04AtanP6 : Rat := ((677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G024082F04AtanH6_exact : hsum (-q11EdgeS003G024082F04AtanDown ^ 2) 6 0 = q11EdgeS003G024082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge8 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (-2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082F04AtanH5_exact : hsum (-q11EdgeS003G024082F04AtanDown ^ 2) 5 1 = q11EdgeS003G024082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge8 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (-2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2963296801218966332481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH6)) = q11EdgeS003G024082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F04AtanDown ^ 2) 5 0 q11EdgeS003G024082F04AtanH6 q11EdgeS003G024082F04AtanH5 q11EdgeS003G024082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e35451f32c2a6395 : q11EdgeS003G024082F04AtanH4 = N3.frac (13271514344549950224775607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanH4_exact : hsum (-q11EdgeS003G024082F04AtanDown ^ 2) 4 2 = q11EdgeS003G024082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge8 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (-2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F04AtanH4 = N3.frac (13271514344549950224775607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e35451f32c2a6395
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2963296801218966332481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2963296801218966332481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH5) = N3.frac (-2963296801218966332481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2963296801218966332481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271514344549950224775607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH5)) = N3.frac (13271514344549950224775607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271514344549950224775607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271514344549950224775607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH5)) = q11EdgeS003G024082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F04AtanDown ^ 2) 4 1 q11EdgeS003G024082F04AtanH5 q11EdgeS003G024082F04AtanH4 q11EdgeS003G024082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f4c28d3f2d35d6b6 : q11EdgeS003G024082F04AtanH3 = N3.frac (16045930004858625938156313925823541664801717513095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanH3_exact : hsum (-q11EdgeS003G024082F04AtanDown ^ 2) 3 3 = q11EdgeS003G024082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge8 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (-2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F04AtanH3 = N3.frac (16045930004858625938156313925823541664801717513095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4c28d3f2d35d6b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F04AtanH4 = N3.frac (13271514344549950224775607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e35451f32c2a6395
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2963296801218966332481 : Int) * (13271514344549950224775607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4369715111615166012031319150795935916220065663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH4) = N3.frac (-4369715111615166012031319150795935916220065663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4369715111615166012031319150795935916220065663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16045930004858625938156313925823541664801717513095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH4)) = N3.frac (16045930004858625938156313925823541664801717513095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16045930004858625938156313925823541664801717513095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16045930004858625938156313925823541664801717513095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH4)) = q11EdgeS003G024082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F04AtanDown ^ 2) 3 2 q11EdgeS003G024082F04AtanH4 q11EdgeS003G024082F04AtanH3 q11EdgeS003G024082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ddc63ded1e0bec51 : q11EdgeS003G024082F04AtanH2 = N3.frac (135809479722655688382192882773570126727291117900413799684158641498325029277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanH2_exact : hsum (-q11EdgeS003G024082F04AtanDown ^ 2) 2 4 = q11EdgeS003G024082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge8 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (-2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F04AtanH2 = N3.frac (135809479722655688382192882773570126727291117900413799684158641498325029277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddc63ded1e0bec51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F04AtanH3 = N3.frac (16045930004858625938156313925823541664801717513095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4c28d3f2d35d6b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2963296801218966332481 : Int) * (16045930004858625938156313925823541664801717513095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-47548853055980999144204956726919798285028431801772018241007200241338695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH3) = N3.frac (-47548853055980999144204956726919798285028431801772018241007200241338695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-47548853055980999144204956726919798285028431801772018241007200241338695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135809479722655688382192882773570126727291117900413799684158641498325029277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH3)) = N3.frac (135809479722655688382192882773570126727291117900413799684158641498325029277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135809479722655688382192882773570126727291117900413799684158641498325029277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135809479722655688382192882773570126727291117900413799684158641498325029277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH3)) = q11EdgeS003G024082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F04AtanDown ^ 2) 2 3 q11EdgeS003G024082F04AtanH3 q11EdgeS003G024082F04AtanH2 q11EdgeS003G024082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ab771cc13ffda0b : q11EdgeS003G024082F04AtanH1 = N3.frac (821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanH1_exact : hsum (-q11EdgeS003G024082F04AtanDown ^ 2) 1 5 = q11EdgeS003G024082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge8 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (-2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F04AtanH1 = N3.frac (821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ab771cc13ffda0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F04AtanH2 = N3.frac (135809479722655688382192882773570126727291117900413799684158641498325029277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddc63ded1e0bec51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2963296801218966332481 : Int) * (135809479722655688382192882773570126727291117900413799684158641498325029277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-402443796837357672298427688018469539649415782878347380518982291437614419997836965242271641046237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH2) = N3.frac (-402443796837357672298427688018469539649415782878347380518982291437614419997836965242271641046237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-402443796837357672298427688018469539649415782878347380518982291437614419997836965242271641046237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH2)) = N3.frac (821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH2)) = q11EdgeS003G024082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F04AtanDown ^ 2) 1 4 q11EdgeS003G024082F04AtanH2 q11EdgeS003G024082F04AtanH1 q11EdgeS003G024082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3ed7c8441c9a846 : q11EdgeS003G024082F04AtanH0 = N3.frac (993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanH0_exact : hsum (-q11EdgeS003G024082F04AtanDown ^ 2) 0 6 = q11EdgeS003G024082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge8 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (-2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F04AtanH0 = N3.frac (993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3ed7c8441c9a846
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F04AtanH1 = N3.frac (821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ab771cc13ffda0b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2963296801218966332481 : Int) * (821147677439038308705188073811222155503092993758676274288054072137241751165553100863113588547443049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-811101428627828596018883892046994206560808017780480704629204383811172037906210253577095335133373760643378232503248791523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH1) = N3.frac (-811101428627828596018883892046994206560808017780480704629204383811172037906210253577095335133373760643378232503248791523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-811101428627828596018883892046994206560808017780480704629204383811172037906210253577095335133373760643378232503248791523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH1)) = N3.frac (993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F04AtanDown ^ 2)) * q11EdgeS003G024082F04AtanH1)) = q11EdgeS003G024082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F04AtanDown ^ 2) 0 5 q11EdgeS003G024082F04AtanH1 q11EdgeS003G024082F04AtanH0 q11EdgeS003G024082F04AtanH1_exact hBridge33
theorem q11EdgeS003G024082F04AtanP0_exact : (q11EdgeS003G024082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b17e61b909d2cb35 : q11EdgeS003G024082F04AtanP1 = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanP1_exact : (q11EdgeS003G024082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G024082F04AtanP1 = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b17e61b909d2cb35
  have hBridge2 : q11EdgeS003G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge10 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2963296801218966332481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F04AtanP0 * (q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2963296801218966332481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2963296801218966332481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F04AtanP0 * (q11EdgeS003G024082F04AtanDown ^ 2)) = q11EdgeS003G024082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04AtanDown ^ 2) 0 q11EdgeS003G024082F04AtanP0 q11EdgeS003G024082F04AtanP1 q11EdgeS003G024082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_42849a7f3befeb64 : q11EdgeS003G024082F04AtanP2 = N3.frac (8781127932114558066183245641322179835615361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanP2_exact : (q11EdgeS003G024082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G024082F04AtanP2 = N3.frac (8781127932114558066183245641322179835615361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42849a7f3befeb64
  have hBridge2 : q11EdgeS003G024082F04AtanP1 = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b17e61b909d2cb35
  have hBridge3 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge10 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2963296801218966332481 : Int) * (2963296801218966332481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8781127932114558066183245641322179835615361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F04AtanP1 * (q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (8781127932114558066183245641322179835615361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8781127932114558066183245641322179835615361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8781127932114558066183245641322179835615361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F04AtanP1 * (q11EdgeS003G024082F04AtanDown ^ 2)) = q11EdgeS003G024082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04AtanDown ^ 2) 1 q11EdgeS003G024082F04AtanP1 q11EdgeS003G024082F04AtanP2 q11EdgeS003G024082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb9c359a3acb32d8 : q11EdgeS003G024082F04AtanP3 = N3.frac (26021088312329586461391150407627469884995151620085188061956840641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanP3_exact : (q11EdgeS003G024082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G024082F04AtanP3 = N3.frac (26021088312329586461391150407627469884995151620085188061956840641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb9c359a3acb32d8
  have hBridge2 : q11EdgeS003G024082F04AtanP2 = N3.frac (8781127932114558066183245641322179835615361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42849a7f3befeb64
  have hBridge3 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge10 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8781127932114558066183245641322179835615361 : Int) * (2963296801218966332481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (26021088312329586461391150407627469884995151620085188061956840641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F04AtanP2 * (q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (26021088312329586461391150407627469884995151620085188061956840641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26021088312329586461391150407627469884995151620085188061956840641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (26021088312329586461391150407627469884995151620085188061956840641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F04AtanP2 * (q11EdgeS003G024082F04AtanDown ^ 2)) = q11EdgeS003G024082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04AtanDown ^ 2) 2 q11EdgeS003G024082F04AtanP2 q11EdgeS003G024082F04AtanP3 q11EdgeS003G024082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22ce95f0befdb4fe : q11EdgeS003G024082F04AtanP4 = N3.frac (77108207760162494693608329413390538419877605945535068334196674758259943036269539160321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanP4_exact : (q11EdgeS003G024082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G024082F04AtanP4 = N3.frac (77108207760162494693608329413390538419877605945535068334196674758259943036269539160321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22ce95f0befdb4fe
  have hBridge2 : q11EdgeS003G024082F04AtanP3 = N3.frac (26021088312329586461391150407627469884995151620085188061956840641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb9c359a3acb32d8
  have hBridge3 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge10 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26021088312329586461391150407627469884995151620085188061956840641 : Int) * (2963296801218966332481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (77108207760162494693608329413390538419877605945535068334196674758259943036269539160321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F04AtanP3 * (q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (77108207760162494693608329413390538419877605945535068334196674758259943036269539160321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77108207760162494693608329413390538419877605945535068334196674758259943036269539160321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (77108207760162494693608329413390538419877605945535068334196674758259943036269539160321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F04AtanP3 * (q11EdgeS003G024082F04AtanDown ^ 2)) = q11EdgeS003G024082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04AtanDown ^ 2) 3 q11EdgeS003G024082F04AtanP3 q11EdgeS003G024082F04AtanP4 q11EdgeS003G024082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95a05aeee1f16a34 : q11EdgeS003G024082F04AtanP5 = N3.frac (228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanP5_exact : (q11EdgeS003G024082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G024082F04AtanP5 = N3.frac (228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95a05aeee1f16a34
  have hBridge2 : q11EdgeS003G024082F04AtanP4 = N3.frac (77108207760162494693608329413390538419877605945535068334196674758259943036269539160321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22ce95f0befdb4fe
  have hBridge3 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge10 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77108207760162494693608329413390538419877605945535068334196674758259943036269539160321 : Int) * (2963296801218966332481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F04AtanP4 * (q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F04AtanP4 * (q11EdgeS003G024082F04AtanDown ^ 2)) = q11EdgeS003G024082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04AtanDown ^ 2) 4 q11EdgeS003G024082F04AtanP4 q11EdgeS003G024082F04AtanP5 q11EdgeS003G024082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d460fa1ed74e48a : q11EdgeS003G024082F04AtanP6 = N3.frac (677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanP6_exact : (q11EdgeS003G024082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G024082F04AtanP6 = N3.frac (677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d460fa1ed74e48a
  have hBridge2 : q11EdgeS003G024082F04AtanP5 = N3.frac (228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95a05aeee1f16a34
  have hBridge3 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54436171809 : Int) * (54436171809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2963296801218966332481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F04AtanDown ^ 2) = (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanDown) := pow_two q11EdgeS003G024082F04AtanDown
  have hBridge10 : (q11EdgeS003G024082F04AtanDown ^ 2) = N3.frac (2963296801218966332481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228494505403416997223174802817321428747214348839089172470837739366299901432981519355427361986832497648686401 : Int) * (2963296801218966332481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F04AtanP5 * (q11EdgeS003G024082F04AtanDown ^ 2)) = N3.frac (677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F04AtanP5 * (q11EdgeS003G024082F04AtanDown ^ 2)) = q11EdgeS003G024082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F04AtanDown ^ 2) 5 q11EdgeS003G024082F04AtanP5 q11EdgeS003G024082F04AtanP6 q11EdgeS003G024082F04AtanP5_exact hBridge19
def q11EdgeS003G024082F04AtanSeries : QI := ⟨((849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Rat) / (5005 * 2 ^ 520)), ((849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G024082F04AtanShifted : QI := ⟨((849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Rat) / (5005 * 2 ^ 520)), ((849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G024082F04AtanPositive : QI := ⟨((498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923 : Rat) / (95462799072265625 * 2 ^ 520)), ((498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G024082F04AtanValue : QI := ⟨((836358533359 : Rat) / 549755813888), ((52272408335 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_9e3aeabb16009f5b : q11EdgeS003G024082F04AtanSeries.lo = N3.frac (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97a7c83018d817c8 : q11EdgeS003G024082F04AtanSeries.hi = N3.frac (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanSeries_exact : atser q11EdgeS003G024082F04AtanRatio = q11EdgeS003G024082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082F04AtanRatio q11EdgeS003G024082F04AtanDown q11EdgeS003G024082F04AtanUp q11EdgeS003G024082F04AtanH0 q11EdgeS003G024082F04AtanP6 q11EdgeS003G024082F04AtanSeries
    q11EdgeS003G024082F04AtanDown_exact q11EdgeS003G024082F04AtanUp_exact q11EdgeS003G024082F04AtanH0_exact q11EdgeS003G024082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F04AtanDown = N3.frac (54436171809) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082F04AtanUp = N3.frac (27218085905) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G024082F04AtanH0 = N3.frac (993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3ed7c8441c9a846
  have hBridge7 : q11EdgeS003G024082F04AtanP6 = N3.frac (677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5d460fa1ed74e48a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (54436171809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54436171809 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (54436171809 : Int) * (993355101634831978421509997329112577410375922221470571735174647884338162438577649678836365677719691342179342977004536158237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (54074448979940370356200698835818703381414036001324792991613426380852910570761763347504550073229499841245324522786956466482142142540733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanH0) = N3.frac (54074448979940370356200698835818703381414036001324792991613426380852910570761763347504550073229499841245324522786956466482142142540733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54436171809 : Int) * (677097036958055406180706033499830724827448937049079496947044654962684873837653098661989243469758788961845939359701118214269290881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (36858570635213526817394194140519694909124012216378116961108613812343838276151973252105274475229720731714818300773685522001382393790712973729 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanP6) = N3.frac (36858570635213526817394194140519694909124012216378116961108613812343838276151973252105274475229720731714818300773685522001382393790712973729) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36858570635213526817394194140519694909124012216378116961108613812343838276151973252105274475229720731714818300773685522001382393790712973729 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (36858570635213526817394194140519694909124012216378116961108613812343838276151973252105274475229720731714818300773685522001382393790712973729 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanP6) / (13 : Rat)) = N3.frac (36858570635213526817394194140519694909124012216378116961108613812343838276151973252105274475229720731714818300773685522001382393790712973729) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((54074448979940370356200698835818703381414036001324792991613426380852910570761763347504550073229499841245324522786956466482142142540733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (36858570635213526817394194140519694909124012216378116961108613812343838276151973252105274475229720731714818300773685522001382393790712973729 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanH0) - ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanP6) / (13 : Rat))) = N3.frac (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((54074448979940370356200698835818703381414036001324792991613426380852910570761763347504550073229499841245324522786956466482142142540733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (36858570635213526817394194140519694909124012216378116961108613812343838276151973252105274475229720731714818300773685522001382393790712973729 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (849835968192690203982997581241119167112838318827028445415298547573432091413058785224205923483700904341217816016464136219094296174189274194475097141764521556769 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanH0) + ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanP6) / (13 : Rat))) = N3.frac (849835968192690203982997581241119167112838318827028445415298547573432091413058785224205923483700904341217816016464136219094296174189274194475097141764521556769) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27218085905 : Int) * 1099511627776 - (54436171809 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G024082F04AtanUp - q11EdgeS003G024082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((849835968192690203982997581241119167112838318827028445415298547573432091413058785224205923483700904341217816016464136219094296174189274194475097141764521556769 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanH0) + ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F04AtanUp - q11EdgeS003G024082F04AtanDown)) = N3.frac (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082F04AtanSeries.lo = N3.frac (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e3aeabb16009f5b
  have hBridge52 : q11EdgeS003G024082F04AtanSeries.hi = N3.frac (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97a7c83018d817c8
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanH0) - ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanP6) / (13 : Rat))) = q11EdgeS003G024082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanH0) + ((q11EdgeS003G024082F04AtanDown * q11EdgeS003G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F04AtanUp - q11EdgeS003G024082F04AtanDown)) = q11EdgeS003G024082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_afaef10470c768b4 : q11EdgeS003G024082F04AtanShifted.lo = N3.frac (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1012c5e32e1bc66 : q11EdgeS003G024082F04AtanShifted.hi = N3.frac (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanShifted_exact : atanS q11EdgeS003G024082F04AtanReduced = q11EdgeS003G024082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082F04AtanReduced q11EdgeS003G024082F04AtanRatio q11EdgeS003G024082F04AtanIndex q11EdgeS003G024082F04AtanSeries q11EdgeS003G024082F04AtanShifted
    q11EdgeS003G024082F04AtanIndex_exact q11EdgeS003G024082F04AtanRatio_exact q11EdgeS003G024082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F04AtanSeries.lo = N3.frac (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e3aeabb16009f5b
  have hBridge5 : q11EdgeS003G024082F04AtanSeries.hi = N3.frac (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97a7c83018d817c8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G024082F04AtanSeries.lo) = N3.frac (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G024082F04AtanSeries.hi) = N3.frac (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G024082F04AtanShifted.lo = N3.frac (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afaef10470c768b4
  have hBridge17 : q11EdgeS003G024082F04AtanShifted.hi = N3.frac (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1012c5e32e1bc66
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G024082F04AtanSeries.lo) = q11EdgeS003G024082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G024082F04AtanSeries.hi) = q11EdgeS003G024082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G024082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8d81fe62aab0f757 : q11EdgeS003G024082F04AtanPositive.lo = N3.frac (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb514647a8ad3212 : q11EdgeS003G024082F04AtanPositive.hi = N3.frac (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F04AtanPositive_exact : atanP q11EdgeS003G024082F04AtanMagnitude = q11EdgeS003G024082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082F04AtanMagnitude q11EdgeS003G024082F04AtanReduced q11EdgeS003G024082F04AtanShifted q11EdgeS003G024082F04AtanPositive
    q11EdgeS003G024082F04AtanReduced_exact q11EdgeS003G024082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F04AtanMagnitude = N3.frac (35031009867537606726301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (35031009867537606726301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33296645242687606726300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082F04AtanShifted.lo = N3.frac (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afaef10470c768b4
  have hBridge24 : q11EdgeS003G024082F04AtanShifted.hi = N3.frac (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1012c5e32e1bc66
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (849835968208314555477329122359184061247953116187300179119336728183482171995983770776998850412403036387050593332119070009356936321780991312749935009722503887649 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F04AtanShifted.hi) = N3.frac (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (849835968192690175601898192126703517719308830626863365389809140962282031359426149719450450846681500220156470089579172798684204578451422253410653922915531785439 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F04AtanShifted.lo) = N3.frac (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082F04AtanPositive.lo = N3.frac (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d81fe62aab0f757
  have hBridge46 : q11EdgeS003G024082F04AtanPositive.hi = N3.frac (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb514647a8ad3212
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F04AtanShifted.hi) = q11EdgeS003G024082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F04AtanShifted.lo) = q11EdgeS003G024082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082F04AtanValue_exact : atanI q11EdgeS003G024082F04AtanArgument = q11EdgeS003G024082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082F04AtanArgument q11EdgeS003G024082F04AtanMagnitude q11EdgeS003G024082F04AtanPositive q11EdgeS003G024082F04AtanValue
    q11EdgeS003G024082F04AtanMagnitude_exact q11EdgeS003G024082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F04AtanArgument = N3.frac (35031009867537606726301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (35031009867537606726301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35031009867537606726301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F04AtanPositive.lo = N3.frac (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d81fe62aab0f757
  have hBridge10 : q11EdgeS003G024082F04AtanPositive.hi = N3.frac (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb514647a8ad3212
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1672717066718 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55481601694602801066850615358813332534397543101300683177489976692831000140072359195519523300127139745087226766620265915943964480538616355493911599571695608901416527748661248 rfl
  have hInt13 : (498487842578351994173553028992744496605133038366803352804318241238232342407862182752533438467326574256137171967795004173191478880570753934481394095897629847448449520387749923 : Int) * 1099511627776 < ((1672717066718 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 272184798155801000121469673293629342602488325707610102249787489253591992880035563748295812941695866385716530314548497192078682899704511489144274012124841991098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G024082F04AtanPositive.lo) = N3.frac (1672717066718) 1099511627776 := root129_rdn_cert (1672717066718 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1672717066720 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55482198690761345202696526605544483391390658448879009879443104002331419554541616013088440488791467793671674039847242635454007626942998337069795164293226687319828135344603135 rfl
  have hInt17 : (498487842578650005571130824230378483985873305535018966100075752308755475677584279102070477435374378278336376426915112726693106837716739982140863127453824660374071173543888861 : Int) * 1099511627776 ≤ (1672717066720 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 272184201159642455985623762046898191745495210360031775547834361944091573465566306930726895753031538337132083041321520472568639753300129507568390447403310912680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G024082F04AtanPositive.hi) = N3.frac (1672717066720) 1099511627776 := root129_rup_cert (1672717066720 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082F04AtanValue.lo = N3.frac (836358533359) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G024082F04AtanValue.hi = N3.frac (52272408335) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672717066718 : Int) * 549755813888 = (836358533359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082F04AtanPositive.lo) = q11EdgeS003G024082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672717066720 : Int) * 34359738368 = (52272408335 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082F04AtanPositive.hi) = q11EdgeS003G024082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082F04 : EV := ⟨⟨((1883887730569 : Rat) / 274877906944), ((470971932667 : Rat) / 68719476736)⟩, ⟨((4233856578711 : Rat) / 2199023255552), ((2116928289413 : Rat) / 1099511627776)⟩, ⟨((836358533359 : Rat) / 549755813888), ((52272408335 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G024082F04AtU_exact : edge q11EdgeS003G024082F04U q11EdgeS003G024082Y = q11EdgeS003G024082F04 := by
  refine q11Edge082_exact q11EdgeS003G024082F04U q11EdgeS003G024082Y q11EdgeS003G024082F04LogArgument q11EdgeS003G024082F04AtanArgument q11EdgeS003G024082F04LogValue q11EdgeS003G024082F04AtanValue q11EdgeS003G024082F04
    q11EdgeS003G024082F04LogArgument_exact q11EdgeS003G024082F04AtanArgument_exact q11EdgeS003G024082F04LogValue_exact q11EdgeS003G024082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F04U = N3.frac (35031009867537606726301) (5114720186568947245000) := rfl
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
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (35031009867537606726301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35031009867537606726301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082F04LogValue.lo = N3.frac (4233856578711) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082F04LogValue.hi = N3.frac (2116928289413) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4233856578711 : Int) * (2199023255552 : Int) = (4233856578711 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.lo) = N3.frac (4233856578711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2116928289413 : Int) * (1099511627776 : Int) = (2116928289413 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.hi) = N3.frac (2116928289413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082F04AtanValue.lo = N3.frac (836358533359) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G024082F04AtanValue.hi = N3.frac (52272408335) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4233856578711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2034833323159 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.lo) - (1 : Rat)) = N3.frac (2034833323159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35031009867537606726301 : Int) * (2034833323159 : Int) * (11247388635906379195609241354240000 : Int) = (71282266222377268691284694797704859 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.lo) - (1 : Rat))) = N3.frac (71282266222377268691284694797704859) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (836358533359 : Int) * (4393511185900929373284859904 : Int) = (2266485396795747258392421875 : Int) * 1022944037313789449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082F04AtanValue.lo) = N3.frac (2266485396795747258392421875) (4393511185900929373284859904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4393511185900929373284859904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((71282266222377268691284694797704859 : Int) * 4393511185900929373284859904 + (2266485396795747258392421875 : Int) * 11247388635906379195609241354240000) * (11247388635906379195609241354240000 : Int) = (77084468838174381672769294797704859 : Int) * 11247388635906379195609241354240000 * 4393511185900929373284859904 := rfl
  have hBridge57 : ((q11EdgeS003G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F04AtanValue.lo)) = N3.frac (77084468838174381672769294797704859) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2116928289413 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1017416661637 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.hi) - (1 : Rat)) = N3.frac (1017416661637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35031009867537606726301 : Int) * (1017416661637 : Int) * (5623694317953189597804620677120000 : Int) = (35641133113202917413025759785614737 : Int) * 5114720186568947245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.hi) - (1 : Rat))) = N3.frac (35641133113202917413025759785614737) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (274594449118808085830303744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (52272408335 : Int) * (274594449118808085830303744 : Int) = (141655337299903575194921875 : Int) * 1022944037313789449 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082F04AtanValue.hi) = N3.frac (141655337299903575194921875) (274594449118808085830303744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (274594449118808085830303744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35641133113202917413025759785614737 : Int) * 274594449118808085830303744 + (141655337299903575194921875 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (38542234421104942633017759785614737 : Int) * 5623694317953189597804620677120000 * 274594449118808085830303744 := rfl
  have hBridge77 : ((q11EdgeS003G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F04AtanValue.hi)) = N3.frac (38542234421104942633017759785614737) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11247388635906379195609241354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7535550922276 : Int) * 11247388635906379195609241354240000 ≤ (77084468838174381672769294797704859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8544604503871400084166924864323584 rfl
  have hInt80 : (77084468838174381672769294797704859 : Int) * 1099511627776 < ((7535550922276 : Int)+1) * 11247388635906379195609241354240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2702784132034979111442316489916415 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F04AtanValue.lo))) = N3.frac (7535550922276) 1099511627776 := root129_rdn_cert (7535550922276 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7535550922672 : Int)-1) * 5623694317953189597804620677120000 < (38542234421104942633017759785614737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1454609024447725539431488696614911 rfl
  have hInt84 : (38542234421104942633017759785614737 : Int) * 1099511627776 ≤ (7535550922672 : Int) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4169085293505464058373131980505088 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F04AtanValue.hi))) = N3.frac (7535550922672) 1099511627776 := root129_rup_cert (7535550922672 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082F04.g.lo = N3.frac (1883887730569) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7535550922276 : Int) * 274877906944 = (1883887730569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F04AtanValue.lo))) = q11EdgeS003G024082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082F04.g.hi = N3.frac (470971932667) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7535550922672 : Int) * 68719476736 = (470971932667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F04AtanValue.hi))) = q11EdgeS003G024082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082F04.l.lo = N3.frac (4233856578711) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4233856578711 : Int) * 2199023255552 = (4233856578711 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.lo) = q11EdgeS003G024082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082F04.l.hi = N3.frac (2116928289413) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2116928289413 : Int) * 1099511627776 = (2116928289413 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F04LogValue.hi) = q11EdgeS003G024082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082F04.a.lo = N3.frac (836358533359) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836358533359 : Int) * 549755813888 = (836358533359 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G024082F04AtanValue.lo = q11EdgeS003G024082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082F04.a.hi = N3.frac (52272408335) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (52272408335 : Int) * 34359738368 = (52272408335 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G024082F04AtanValue.hi = q11EdgeS003G024082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082F04_exact : edge (q11EdgeS003G024082X + frequencyEdge 4) q11EdgeS003G024082Y = q11EdgeS003G024082F04 := by
  rw [q11EdgeS003G024082F04U_exact]
  exact q11EdgeS003G024082F04AtU_exact

end Li2Lean.P0.Q11Data
end
