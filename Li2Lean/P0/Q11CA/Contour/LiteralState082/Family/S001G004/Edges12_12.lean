/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082F03U : Rat := ((1846970411077750407861 : Rat) / 312864323564914445000)
def q11EdgeS001G004082F03LogArgument : Rat := ((3411896746023829276851098977664551850595321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082F03AtanArgument : Rat := ((615656803692583469287 : Rat) / 8144845862500000000)
theorem q11EdgeS001G004082F03U_exact : q11EdgeS001G004082X + frequencyEdge 3 = q11EdgeS001G004082F03U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 2 + (7 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (1846970411077750407861 : Int) * 312864323564914445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G004082X + frequencyEdge 3) = N3.frac (1846970411077750407861) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082F03U = N3.frac (1846970411077750407861) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1846970411077750407861 : Int) * 312864323564914445000 = (1846970411077750407861 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X + frequencyEdge 3) = q11EdgeS001G004082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082F03LogArgument_exact : q11EdgeS001G004082F03U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082F03LogArgument := by
  have hBridge1 : q11EdgeS001G004082F03U = N3.frac (1846970411077750407861) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846970411077750407861 : Int) * (1846970411077750407861 : Int) * (97884084959731480094819800169658025000000 : Int) = (3411299699396714326530942727664551850595321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082F03U * q11EdgeS001G004082F03U) = N3.frac (3411299699396714326530942727664551850595321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03U ^ 2) = (q11EdgeS001G004082F03U * q11EdgeS001G004082F03U) := pow_two q11EdgeS001G004082F03U
  have hBridge8 : (q11EdgeS001G004082F03U ^ 2) = N3.frac (3411299699396714326530942727664551850595321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3411299699396714326530942727664551850595321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (3411896746023829276851098977664551850595321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082F03U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (3411896746023829276851098977664551850595321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082F03LogArgument = N3.frac (3411896746023829276851098977664551850595321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3411896746023829276851098977664551850595321 : Int) * 97884084959731480094819800169658025000000 = (3411896746023829276851098977664551850595321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082F03U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082F03AtanArgument_exact : q11EdgeS001G004082F03U / q11EdgeS001G004082Y = q11EdgeS001G004082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G004082F03U = N3.frac (1846970411077750407861) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1846970411077750407861 : Int) * 62572864712982889 * (8144845862500000000 : Int) = (615656803692583469287 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082F03U / q11EdgeS001G004082Y) = N3.frac (615656803692583469287) (8144845862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082F03AtanArgument = N3.frac (615656803692583469287) (8144845862500000000) := rfl
  have hInt10 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (615656803692583469287 : Int) * 8144845862500000000 = (615656803692583469287 : Int) * 8144845862500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082F03U / q11EdgeS001G004082Y) = q11EdgeS001G004082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082F03LogK : Int := 5
def q11EdgeS001G004082F03LogDown : Rat := ((299415067271 : Rat) / 274877906944)
def q11EdgeS001G004082F03LogUp : Rat := ((1197660269085 : Rat) / 1099511627776)
def q11EdgeS001G004082F03LogY : Rat := ((24537160327 : Rat) / 574292974215)
theorem q11EdgeS001G004082F03LogK_exact : logRed q11EdgeS001G004082F03LogArgument = q11EdgeS001G004082F03LogK := by
  have hBridge1 : q11EdgeS001G004082F03LogArgument = N3.frac (3411896746023829276851098977664551850595321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3554628880016873566894847928020409900919 : Int) * 3411896746023829276851098977664551850595321 + (123901926590428329394544761911707444188591 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082F03LogArgument.num = (3411896746023829276851098977664551850595321 : Int) ∧ q11EdgeS001G004082F03LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (-3554628880016873566894847928020409900919) (123901926590428329394544761911707444188591) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3411896746023829276851098977664551850595321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3411896746023829276851098977664551850595321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3411896746023829276851098977664551850595321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3132290718711407363034233605429056800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3411896746023829276851098977664551850595321 : Int) * 1 * (3132290718711407363034233605429056800000000 : Int) = (3411896746023829276851098977664551850595321 : Int) * 97884084959731480094819800169658025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082F03LogArgument / pow2z (5 : Int)) = N3.frac (3411896746023829276851098977664551850595321) (3132290718711407363034233605429056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3132290718711407363034233605429056800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132290718711407363034233605429056799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3411896746023829276851098977664551850595321 : Int) * 3 ≤ (4 : Int) * 3132290718711407363034233605429056800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2293472636774141621583637488722571648214037 rfl
  have hBridge42 : (q11EdgeS001G004082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3132290718711407363034233605429056800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132290718711407363034233605429056799999999 rfl
  have hInt45 : (2 : Int) * 3132290718711407363034233605429056800000000 ≤ (3411896746023829276851098977664551850595321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3971108800648673104484829722135541951785963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G004082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G004082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3411896746023829276851098977664551850595321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G004082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G004082F03LogDown_exact : rdn (q11EdgeS001G004082F03LogArgument / pow2z q11EdgeS001G004082F03LogK) = q11EdgeS001G004082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogArgument = N3.frac (3411896746023829276851098977664551850595321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3132290718711407363034233605429056800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3411896746023829276851098977664551850595321 : Int) * 1 * (3132290718711407363034233605429056800000000 : Int) = (3411896746023829276851098977664551850595321 : Int) * 97884084959731480094819800169658025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F03LogArgument / pow2z q11EdgeS001G004082F03LogK) = N3.frac (3411896746023829276851098977664551850595321) (3132290718711407363034233605429056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3132290718711407363034233605429056800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197660269084 : Int) * 3132290718711407363034233605429056800000000 ≤ (3411896746023829276851098977664551850595321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3078287723357697924561221781294576159236096 rfl
  have hInt18 : (3411896746023829276851098977664551850595321 : Int) * 1099511627776 < ((1197660269084 : Int)+1) * 3132290718711407363034233605429056800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54002995353709438473011824134480640763903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082F03LogArgument / pow2z q11EdgeS001G004082F03LogK)) = N3.frac (1197660269084) 1099511627776 := root129_rdn_cert (1197660269084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F03LogDown = N3.frac (299415067271) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197660269084 : Int) * 274877906944 = (299415067271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082F03LogArgument / pow2z q11EdgeS001G004082F03LogK)) = q11EdgeS001G004082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F03LogUp_exact : rup (q11EdgeS001G004082F03LogArgument / pow2z q11EdgeS001G004082F03LogK) = q11EdgeS001G004082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogArgument = N3.frac (3411896746023829276851098977664551850595321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3132290718711407363034233605429056800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3411896746023829276851098977664551850595321 : Int) * 1 * (3132290718711407363034233605429056800000000 : Int) = (3411896746023829276851098977664551850595321 : Int) * 97884084959731480094819800169658025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F03LogArgument / pow2z q11EdgeS001G004082F03LogK) = N3.frac (3411896746023829276851098977664551850595321) (3132290718711407363034233605429056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3132290718711407363034233605429056800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197660269085 : Int)-1) * 3132290718711407363034233605429056800000000 < (3411896746023829276851098977664551850595321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3078287723357697924561221781294576159236095 rfl
  have hInt18 : (3411896746023829276851098977664551850595321 : Int) * 1099511627776 ≤ (1197660269085 : Int) * 3132290718711407363034233605429056800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54002995353709438473011824134480640763904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082F03LogArgument / pow2z q11EdgeS001G004082F03LogK)) = N3.frac (1197660269085) 1099511627776 := root129_rup_cert (1197660269085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F03LogUp = N3.frac (1197660269085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197660269085 : Int) * 1099511627776 = (1197660269085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082F03LogArgument / pow2z q11EdgeS001G004082F03LogK)) = q11EdgeS001G004082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F03LogY_exact : logCoordinate q11EdgeS001G004082F03LogDown = q11EdgeS001G004082F03LogY := by
  have hBridge1 : q11EdgeS001G004082F03LogDown = N3.frac (299415067271) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((299415067271 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (24537160327 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082F03LogDown - (1 : Rat)) = N3.frac (24537160327) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((299415067271 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (574292974215 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082F03LogDown + (1 : Rat)) = N3.frac (574292974215) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24537160327 : Int) * 274877906944 * (574292974215 : Int) = (24537160327 : Int) * 274877906944 * (574292974215 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082F03LogDown - (1 : Rat)) / (q11EdgeS001G004082F03LogDown + (1 : Rat))) = N3.frac (24537160327) (574292974215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082F03LogDown = ((q11EdgeS001G004082F03LogDown - (1 : Rat)) / (q11EdgeS001G004082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082F03LogDown = N3.frac (24537160327) (574292974215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt23 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24537160327 : Int) * 574292974215 = (24537160327 : Int) * 574292974215 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082F03LogDown = q11EdgeS001G004082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082F03LogH0 : Rat := ((11135929447299447126438855468444894259788155086366854839876927361808692028416219477812033739650091451878391932321305684 : Rat) / 11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375)
def q11EdgeS001G004082F03LogH1 : Rat := ((11260295166783966422130980891336094341584769258821569745989672638404377307995890153095131000221 : Rat) / 33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375)
def q11EdgeS001G004082F03LogH2 : Rat := ((20489185770298862808734598808335098365853897145151234638707051346840224 : Rat) / 102312331254277768257620966219636846130966819738555339844873750168734375)
def q11EdgeS001G004082F03LogH3 : Rat := ((44379258509431101238280175460935345496518164981 : Rat) / 310213700205976885085811165393688195333100844375)
def q11EdgeS001G004082F03LogH4 : Rat := ((44856237934469547262356 : Rat) / 403104069173313022614275)
def q11EdgeS001G004082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F03LogP1 : Rat := ((602072236912902746929 : Rat) / 329812420232710654866225)
def q11EdgeS001G004082F03LogP2 : Rat := ((362490978461306493021561751838513818931041 : Rat) / 108776232539758128536583135917267289272645750625)
def q11EdgeS001G004082F03LogP3 : Rat := ((218245754262945649709117751359058418359691665996749451325523089 : Rat) / 35875752517733762895529429713379153838131222505727197088462224085140625)
def q11EdgeS001G004082F03LogP4 : Rat := ((131399709465835367839075869526524545829243066724772719149231808963900612115913343681 : Rat) / 11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625)
def q11EdgeS001G004082F03LogP5 : Rat := ((79112117007801021239788527517452398731900307884541253399851063429754843101725272211417971116110144305649 : Rat) / 3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625)
def q11EdgeS001G004082F03LogP6 : Rat := ((47631209253802059232712983341234514689821182687486169556669479029875023522589922398643490181363586474437691603113559472101921 : Rat) / 1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625)
theorem q11EdgeS001G004082F03LogH6_exact : hsum (q11EdgeS001G004082F03LogY ^ 2) 6 0 = q11EdgeS001G004082F03LogH6 := by
  have hBridge1 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt2 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge6 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge8 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082F03LogH5_exact : hsum (q11EdgeS001G004082F03LogY ^ 2) 5 1 = q11EdgeS001G004082F03LogH5 := by
  have hBridge1 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt2 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge6 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge8 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (602072236912902746929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 329812420232710654866225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH6)) = q11EdgeS001G004082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 5 0 q11EdgeS001G004082F03LogH6 q11EdgeS001G004082F03LogH5 q11EdgeS001G004082F03LogH6_exact hBridge32
theorem q11EdgeS001G004082F03LogH4_exact : hsum (q11EdgeS001G004082F03LogY ^ 2) 4 2 = q11EdgeS001G004082F03LogH4 := by
  have hBridge1 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt2 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge6 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge8 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogH4 = N3.frac (44856237934469547262356) (403104069173313022614275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3627936622559817203528475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (602072236912902746929 : Int) * (1 : Int) * (3627936622559817203528475 : Int) = (602072236912902746929 : Int) * 329812420232710654866225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH5) = N3.frac (602072236912902746929) (3627936622559817203528475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3627936622559817203528475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403104069173313022614275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3627936622559817203528475 + (602072236912902746929 : Int) * 9) * (403104069173313022614275 : Int) = (44856237934469547262356 : Int) * 9 * 3627936622559817203528475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH5)) = N3.frac (44856237934469547262356) (403104069173313022614275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403104069173313022614275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403104069173313022614275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44856237934469547262356 : Int) * 403104069173313022614275 = (44856237934469547262356 : Int) * 403104069173313022614275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH5)) = q11EdgeS001G004082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 4 1 q11EdgeS001G004082F03LogH5 q11EdgeS001G004082F03LogH4 q11EdgeS001G004082F03LogH5_exact hBridge32
theorem q11EdgeS001G004082F03LogH3_exact : hsum (q11EdgeS001G004082F03LogY ^ 2) 3 3 = q11EdgeS001G004082F03LogH3 := by
  have hBridge1 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt2 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge6 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge8 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogH3 = N3.frac (44379258509431101238280175460935345496518164981) (310213700205976885085811165393688195333100844375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F03LogH4 = N3.frac (44856237934469547262356) (403104069173313022614275) := rfl
  have hInt19 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403104069173313022614275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44316242886568126440830166484812599333300120625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (602072236912902746929 : Int) * (44856237934469547262356 : Int) * (44316242886568126440830166484812599333300120625 : Int) = (9002231837567828207144139446106594745434908 : Int) * 329812420232710654866225 * 403104069173313022614275 := rfl
  have hBridge23 : ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH4) = N3.frac (9002231837567828207144139446106594745434908) (44316242886568126440830166484812599333300120625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44316242886568126440830166484812599333300120625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (310213700205976885085811165393688195333100844375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44316242886568126440830166484812599333300120625 + (9002231837567828207144139446106594745434908 : Int) * 7) * (310213700205976885085811165393688195333100844375 : Int) = (44379258509431101238280175460935345496518164981 : Int) * 7 * 44316242886568126440830166484812599333300120625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH4)) = N3.frac (44379258509431101238280175460935345496518164981) (310213700205976885085811165393688195333100844375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310213700205976885085811165393688195333100844375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (310213700205976885085811165393688195333100844375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44379258509431101238280175460935345496518164981 : Int) * 310213700205976885085811165393688195333100844375 = (44379258509431101238280175460935345496518164981 : Int) * 310213700205976885085811165393688195333100844375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH4)) = q11EdgeS001G004082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 3 2 q11EdgeS001G004082F03LogH4 q11EdgeS001G004082F03LogH3 q11EdgeS001G004082F03LogH4_exact hBridge32
theorem q11EdgeS001G004082F03LogH2_exact : hsum (q11EdgeS001G004082F03LogY ^ 2) 2 4 = q11EdgeS001G004082F03LogH2 := by
  have hBridge1 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt2 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge6 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge8 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogH2 = N3.frac (20489185770298862808734598808335098365853897145151234638707051346840224) (102312331254277768257620966219636846130966819738555339844873750168734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F03LogH3 = N3.frac (44379258509431101238280175460935345496518164981) (310213700205976885085811165393688195333100844375) := rfl
  have hInt19 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310213700205976885085811165393688195333100844375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102312331254277768257620966219636846130966819738555339844873750168734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (602072236912902746929 : Int) * (44379258509431101238280175460935345496518164981 : Int) * (102312331254277768257620966219636846130966819738555339844873750168734375 : Int) = (26719519443309157210405564407729139660533197440166669732301313093349 : Int) * 329812420232710654866225 * 310213700205976885085811165393688195333100844375 := rfl
  have hBridge23 : ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH3) = N3.frac (26719519443309157210405564407729139660533197440166669732301313093349) (102312331254277768257620966219636846130966819738555339844873750168734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102312331254277768257620966219636846130966819738555339844873750168734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102312331254277768257620966219636846130966819738555339844873750168734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102312331254277768257620966219636846130966819738555339844873750168734375 + (26719519443309157210405564407729139660533197440166669732301313093349 : Int) * 5) * (102312331254277768257620966219636846130966819738555339844873750168734375 : Int) = (20489185770298862808734598808335098365853897145151234638707051346840224 : Int) * 5 * 102312331254277768257620966219636846130966819738555339844873750168734375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH3)) = N3.frac (20489185770298862808734598808335098365853897145151234638707051346840224) (102312331254277768257620966219636846130966819738555339844873750168734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102312331254277768257620966219636846130966819738555339844873750168734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102312331254277768257620966219636846130966819738555339844873750168734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20489185770298862808734598808335098365853897145151234638707051346840224 : Int) * 102312331254277768257620966219636846130966819738555339844873750168734375 = (20489185770298862808734598808335098365853897145151234638707051346840224 : Int) * 102312331254277768257620966219636846130966819738555339844873750168734375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH3)) = q11EdgeS001G004082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 2 3 q11EdgeS001G004082F03LogH3 q11EdgeS001G004082F03LogH2 q11EdgeS001G004082F03LogH3_exact hBridge32
theorem q11EdgeS001G004082F03LogH1_exact : hsum (q11EdgeS001G004082F03LogY ^ 2) 1 5 = q11EdgeS001G004082F03LogH1 := by
  have hBridge1 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt2 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge6 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge8 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogH1 = N3.frac (11260295166783966422130980891336094341584769258821569745989672638404377307995890153095131000221) (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F03LogH2 = N3.frac (20489185770298862808734598808335098365853897145151234638707051346840224) (102312331254277768257620966219636846130966819738555339844873750168734375) := rfl
  have hInt19 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102312331254277768257620966219636846130966819738555339844873750168734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (602072236912902746929 : Int) * (20489185770298862808734598808335098365853897145151234638707051346840224 : Int) * (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 : Int) = (12335969909247852691556490914475979697061483182806662117575399688170387241873153614069672096 : Int) * 329812420232710654866225 * 102312331254277768257620966219636846130966819738555339844873750168734375 := rfl
  have hBridge23 : ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH2) = N3.frac (12335969909247852691556490914475979697061483182806662117575399688170387241873153614069672096) (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 + (12335969909247852691556490914475979697061483182806662117575399688170387241873153614069672096 : Int) * 3) * (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 : Int) = (11260295166783966422130980891336094341584769258821569745989672638404377307995890153095131000221 : Int) * 3 * 33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH2)) = N3.frac (11260295166783966422130980891336094341584769258821569745989672638404377307995890153095131000221) (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11260295166783966422130980891336094341584769258821569745989672638404377307995890153095131000221 : Int) * 33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 = (11260295166783966422130980891336094341584769258821569745989672638404377307995890153095131000221 : Int) * 33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH2)) = q11EdgeS001G004082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 1 4 q11EdgeS001G004082F03LogH2 q11EdgeS001G004082F03LogH1 q11EdgeS001G004082F03LogH2_exact hBridge32
theorem q11EdgeS001G004082F03LogH0_exact : hsum (q11EdgeS001G004082F03LogY ^ 2) 0 6 = q11EdgeS001G004082F03LogH0 := by
  have hBridge1 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt2 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge6 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge8 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F03LogH0 = N3.frac (11135929447299447126438855468444894259788155086366854839876927361808692028416219477812033739650091451878391932321305684) (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F03LogH1 = N3.frac (11260295166783966422130980891336094341584769258821569745989672638404377307995890153095131000221) (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375) := rfl
  have hInt19 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (602072236912902746929 : Int) * (11260295166783966422130980891336094341584769258821569745989672638404377307995890153095131000221 : Int) * (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 : Int) = (6779511099365169981709744695597467781278819192601794713484800624901875851277573247251570238619061405712854206071309 : Int) * 329812420232710654866225 * 33743877590624155708318273201264855085663123326916289251616291716148620762262050998443183984375 := rfl
  have hBridge23 : ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH1) = N3.frac (6779511099365169981709744695597467781278819192601794713484800624901875851277573247251570238619061405712854206071309) (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 + (6779511099365169981709744695597467781278819192601794713484800624901875851277573247251570238619061405712854206071309 : Int) * 1) * (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 : Int) = (11135929447299447126438855468444894259788155086366854839876927361808692028416219477812033739650091451878391932321305684 : Int) * 1 * 11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH1)) = N3.frac (11135929447299447126438855468444894259788155086366854839876927361808692028416219477812033739650091451878391932321305684) (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11135929447299447126438855468444894259788155086366854839876927361808692028416219477812033739650091451878391932321305684 : Int) * 11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 = (11135929447299447126438855468444894259788155086366854839876927361808692028416219477812033739650091451878391932321305684 : Int) * 11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F03LogY ^ 2) * q11EdgeS001G004082F03LogH1)) = q11EdgeS001G004082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 0 5 q11EdgeS001G004082F03LogH1 q11EdgeS001G004082F03LogH0 q11EdgeS001G004082F03LogH1_exact hBridge32
theorem q11EdgeS001G004082F03LogP0_exact : (q11EdgeS001G004082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F03LogP0 := by
  have hBridge1 : q11EdgeS001G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082F03LogP1_exact : (q11EdgeS001G004082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F03LogP1 := by
  have hBridge1 : q11EdgeS001G004082F03LogP1 = N3.frac (602072236912902746929) (329812420232710654866225) := rfl
  have hBridge2 : q11EdgeS001G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt4 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge8 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge10 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (602072236912902746929 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 1 * 329812420232710654866225 := rfl
  have hBridge15 : (q11EdgeS001G004082F03LogP0 * (q11EdgeS001G004082F03LogY ^ 2)) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (602072236912902746929 : Int) * 329812420232710654866225 = (602072236912902746929 : Int) * 329812420232710654866225 := rfl
  have hBridge19 : (q11EdgeS001G004082F03LogP0 * (q11EdgeS001G004082F03LogY ^ 2)) = q11EdgeS001G004082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 0 q11EdgeS001G004082F03LogP0 q11EdgeS001G004082F03LogP1 q11EdgeS001G004082F03LogP0_exact hBridge19
theorem q11EdgeS001G004082F03LogP2_exact : (q11EdgeS001G004082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F03LogP2 := by
  have hBridge1 : q11EdgeS001G004082F03LogP2 = N3.frac (362490978461306493021561751838513818931041) (108776232539758128536583135917267289272645750625) := rfl
  have hBridge2 : q11EdgeS001G004082F03LogP1 = N3.frac (602072236912902746929) (329812420232710654866225) := rfl
  have hBridge3 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt4 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge8 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge10 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge9.trans hBridge8
  have hInt11 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108776232539758128536583135917267289272645750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602072236912902746929 : Int) * (602072236912902746929 : Int) * (108776232539758128536583135917267289272645750625 : Int) = (362490978461306493021561751838513818931041 : Int) * 329812420232710654866225 * 329812420232710654866225 := rfl
  have hBridge15 : (q11EdgeS001G004082F03LogP1 * (q11EdgeS001G004082F03LogY ^ 2)) = N3.frac (362490978461306493021561751838513818931041) (108776232539758128536583135917267289272645750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108776232539758128536583135917267289272645750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108776232539758128536583135917267289272645750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (362490978461306493021561751838513818931041 : Int) * 108776232539758128536583135917267289272645750625 = (362490978461306493021561751838513818931041 : Int) * 108776232539758128536583135917267289272645750625 := rfl
  have hBridge19 : (q11EdgeS001G004082F03LogP1 * (q11EdgeS001G004082F03LogY ^ 2)) = q11EdgeS001G004082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 1 q11EdgeS001G004082F03LogP1 q11EdgeS001G004082F03LogP2 q11EdgeS001G004082F03LogP1_exact hBridge19
theorem q11EdgeS001G004082F03LogP3_exact : (q11EdgeS001G004082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F03LogP3 := by
  have hBridge1 : q11EdgeS001G004082F03LogP3 = N3.frac (218245754262945649709117751359058418359691665996749451325523089) (35875752517733762895529429713379153838131222505727197088462224085140625) := rfl
  have hBridge2 : q11EdgeS001G004082F03LogP2 = N3.frac (362490978461306493021561751838513818931041) (108776232539758128536583135917267289272645750625) := rfl
  have hBridge3 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt4 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge8 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge10 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge9.trans hBridge8
  have hInt11 : (108776232539758128536583135917267289272645750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35875752517733762895529429713379153838131222505727197088462224085140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (362490978461306493021561751838513818931041 : Int) * (602072236912902746929 : Int) * (35875752517733762895529429713379153838131222505727197088462224085140625 : Int) = (218245754262945649709117751359058418359691665996749451325523089 : Int) * 108776232539758128536583135917267289272645750625 * 329812420232710654866225 := rfl
  have hBridge15 : (q11EdgeS001G004082F03LogP2 * (q11EdgeS001G004082F03LogY ^ 2)) = N3.frac (218245754262945649709117751359058418359691665996749451325523089) (35875752517733762895529429713379153838131222505727197088462224085140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35875752517733762895529429713379153838131222505727197088462224085140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35875752517733762895529429713379153838131222505727197088462224085140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218245754262945649709117751359058418359691665996749451325523089 : Int) * 35875752517733762895529429713379153838131222505727197088462224085140625 = (218245754262945649709117751359058418359691665996749451325523089 : Int) * 35875752517733762895529429713379153838131222505727197088462224085140625 := rfl
  have hBridge19 : (q11EdgeS001G004082F03LogP2 * (q11EdgeS001G004082F03LogY ^ 2)) = q11EdgeS001G004082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 2 q11EdgeS001G004082F03LogP2 q11EdgeS001G004082F03LogP3 q11EdgeS001G004082F03LogP2_exact hBridge19
theorem q11EdgeS001G004082F03LogP4_exact : (q11EdgeS001G004082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F03LogP4 := by
  have hBridge1 : q11EdgeS001G004082F03LogP4 = N3.frac (131399709465835367839075869526524545829243066724772719149231808963900612115913343681) (11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625) := rfl
  have hBridge2 : q11EdgeS001G004082F03LogP3 = N3.frac (218245754262945649709117751359058418359691665996749451325523089) (35875752517733762895529429713379153838131222505727197088462224085140625) := rfl
  have hBridge3 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt4 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge8 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge10 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge9.trans hBridge8
  have hInt11 : (35875752517733762895529429713379153838131222505727197088462224085140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218245754262945649709117751359058418359691665996749451325523089 : Int) * (602072236912902746929 : Int) * (11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625 : Int) = (131399709465835367839075869526524545829243066724772719149231808963900612115913343681 : Int) * 35875752517733762895529429713379153838131222505727197088462224085140625 * 329812420232710654866225 := rfl
  have hBridge15 : (q11EdgeS001G004082F03LogP3 * (q11EdgeS001G004082F03LogY ^ 2)) = N3.frac (131399709465835367839075869526524545829243066724772719149231808963900612115913343681) (11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131399709465835367839075869526524545829243066724772719149231808963900612115913343681 : Int) * 11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625 = (131399709465835367839075869526524545829243066724772719149231808963900612115913343681 : Int) * 11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625 := rfl
  have hBridge19 : (q11EdgeS001G004082F03LogP3 * (q11EdgeS001G004082F03LogY ^ 2)) = q11EdgeS001G004082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 3 q11EdgeS001G004082F03LogP3 q11EdgeS001G004082F03LogP4 q11EdgeS001G004082F03LogP3_exact hBridge19
theorem q11EdgeS001G004082F03LogP5_exact : (q11EdgeS001G004082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F03LogP5 := by
  have hBridge1 : q11EdgeS001G004082F03LogP5 = N3.frac (79112117007801021239788527517452398731900307884541253399851063429754843101725272211417971116110144305649) (3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625) := rfl
  have hBridge2 : q11EdgeS001G004082F03LogP4 = N3.frac (131399709465835367839075869526524545829243066724772719149231808963900612115913343681) (11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625) := rfl
  have hBridge3 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt4 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge8 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge10 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge9.trans hBridge8
  have hInt11 : (11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131399709465835367839075869526524545829243066724772719149231808963900612115913343681 : Int) * (602072236912902746929 : Int) * (3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625 : Int) = (79112117007801021239788527517452398731900307884541253399851063429754843101725272211417971116110144305649 : Int) * 11832268765543535118501212680963001133933822465282335192125193199168996890663316583869687890625 * 329812420232710654866225 := rfl
  have hBridge15 : (q11EdgeS001G004082F03LogP4 * (q11EdgeS001G004082F03LogY ^ 2)) = N3.frac (79112117007801021239788527517452398731900307884541253399851063429754843101725272211417971116110144305649) (3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79112117007801021239788527517452398731900307884541253399851063429754843101725272211417971116110144305649 : Int) * 3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625 = (79112117007801021239788527517452398731900307884541253399851063429754843101725272211417971116110144305649 : Int) * 3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625 := rfl
  have hBridge19 : (q11EdgeS001G004082F03LogP4 * (q11EdgeS001G004082F03LogY ^ 2)) = q11EdgeS001G004082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 4 q11EdgeS001G004082F03LogP4 q11EdgeS001G004082F03LogP5 q11EdgeS001G004082F03LogP4_exact hBridge19
theorem q11EdgeS001G004082F03LogP6_exact : (q11EdgeS001G004082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F03LogP6 := by
  have hBridge1 : q11EdgeS001G004082F03LogP6 = N3.frac (47631209253802059232712983341234514689821182687486169556669479029875023522589922398643490181363586474437691603113559472101921) (1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625) := rfl
  have hBridge2 : q11EdgeS001G004082F03LogP5 = N3.frac (79112117007801021239788527517452398731900307884541253399851063429754843101725272211417971116110144305649) (3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625) := rfl
  have hBridge3 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hInt4 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge8 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge10 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge9.trans hBridge8
  have hInt11 : (3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79112117007801021239788527517452398731900307884541253399851063429754843101725272211417971116110144305649 : Int) * (602072236912902746929 : Int) * (1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625 : Int) = (47631209253802059232712983341234514689821182687486169556669479029875023522589922398643490181363586474437691603113559472101921 : Int) * 3902429198407820945770687461574428745249164405372790028823544794181329014535758849652585955507918890165744611806640625 * 329812420232710654866225 := rfl
  have hBridge15 : (q11EdgeS001G004082F03LogP5 * (q11EdgeS001G004082F03LogY ^ 2)) = N3.frac (47631209253802059232712983341234514689821182687486169556669479029875023522589922398643490181363586474437691603113559472101921) (1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47631209253802059232712983341234514689821182687486169556669479029875023522589922398643490181363586474437691603113559472101921 : Int) * 1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625 = (47631209253802059232712983341234514689821182687486169556669479029875023522589922398643490181363586474437691603113559472101921 : Int) * 1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625 := rfl
  have hBridge19 : (q11EdgeS001G004082F03LogP5 * (q11EdgeS001G004082F03LogY ^ 2)) = q11EdgeS001G004082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03LogY ^ 2) 5 q11EdgeS001G004082F03LogP5 q11EdgeS001G004082F03LogP6 q11EdgeS001G004082F03LogP5_exact hBridge19
def q11EdgeS001G004082F03LogPositive : QI := ⟨((3904629314663 : Rat) / 1099511627776), ((3904629314665 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082F03LogPositive_exact : logPos q11EdgeS001G004082F03LogArgument q11EdgeS001G004082F03LogK = q11EdgeS001G004082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082F03LogArgument q11EdgeS001G004082F03LogK q11EdgeS001G004082F03LogDown q11EdgeS001G004082F03LogUp q11EdgeS001G004082F03LogY q11EdgeS001G004082F03LogH0 q11EdgeS001G004082F03LogP6 q11EdgeS001G004082F03LogPositive
    q11EdgeS001G004082F03LogDown_exact q11EdgeS001G004082F03LogUp_exact q11EdgeS001G004082F03LogY_exact q11EdgeS001G004082F03LogH0_exact q11EdgeS001G004082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F03LogDown = N3.frac (299415067271) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G004082F03LogUp = N3.frac (1197660269085) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082F03LogY = N3.frac (24537160327) (574292974215) := rfl
  have hBridge7 : q11EdgeS001G004082F03LogH0 = N3.frac (11135929447299447126438855468444894259788155086366854839876927361808692028416219477812033739650091451878391932321305684) (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375) := rfl
  have hBridge8 : q11EdgeS001G004082F03LogP6 = N3.frac (47631209253802059232712983341234514689821182687486169556669479029875023522589922398643490181363586474437691603113559472101921) (1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (299415067271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299415067270 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (574292974215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574292974214 rfl
  have hInt15 : (0 : Int) * 574292974215 ≤ (24537160327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24537160327 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G004082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24537160327 : Int) * (11135929447299447126438855468444894259788155086366854839876927361808692028416219477812033739650091451878391932321305684 : Int) * (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 : Int) = (273244086238547031319889637191613059816983950409724049144796079624833013003415617214294091039727670834952308150311210846284398668 : Int) * 574292974215 * 11129149936200081956457145723749296792006876267174253045163442561183790152564941904564782169411472390472679078115234375 := rfl
  have hBridge21 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0) = N3.frac (273244086238547031319889637191613059816983950409724049144796079624833013003415617214294091039727670834952308150311210846284398668) (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (273244086238547031319889637191613059816983950409724049144796079624833013003415617214294091039727670834952308150311210846284398668 : Int) * (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 : Int) = (546488172477094062639779274383226119633967900819448098289592159249666026006831234428588182079455341669904616300622421692568797336 : Int) * 1 * 6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) = N3.frac (546488172477094062639779274383226119633967900819448098289592159249666026006831234428588182079455341669904616300622421692568797336) (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (739155039352845555150172592896071273410335185833109939547259145840453046492859612983271796786286856510559360419317950417596076175472771293600638427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24537160327 : Int) * (47631209253802059232712983341234514689821182687486169556669479029875023522589922398643490181363586474437691603113559472101921 : Int) * (739155039352845555150172592896071273410335185833109939547259145840453046492859612983271796786286856510559360419317950417596076175472771293600638427734375 : Int) = (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167 : Int) * 574292974215 * 1287069618713680427381880700161529266550989344899502863139443580003597043470161361641849207149257718367052407941180354245884087748926025390625 := rfl
  have hBridge31 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) = N3.frac (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167) (739155039352845555150172592896071273410335185833109939547259145840453046492859612983271796786286856510559360419317950417596076175472771293600638427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (574292974215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24537160327 : Int) * (24537160327 : Int) * (329812420232710654866225 : Int) = (602072236912902746929 : Int) * 574292974215 * 574292974215 := rfl
  have hBridge36 : (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) = N3.frac (602072236912902746929) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G004082F03LogY ^ 2) = (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogY) := pow_two q11EdgeS001G004082F03LogY
  have hBridge38 : (q11EdgeS001G004082F03LogY ^ 2) = N3.frac (602072236912902746929) (329812420232710654866225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 329812420232710654866225 - (602072236912902746929 : Int) * 1) * (329812420232710654866225 : Int) = (329210347995797752119296 : Int) * 1 * 329812420232710654866225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2)) = N3.frac (329210347995797752119296) (329812420232710654866225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (739155039352845555150172592896071273410335185833109939547259145840453046492859612983271796786286856510559360419317950417596076175472771293600638427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (329812420232710654866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (737805712582026525152097546595480898904161106249973307643547648795536844748935816708470723016349575274744080947208854537633171821421822109286400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (329210347995797752119296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167 : Int) * 329812420232710654866225 * (737805712582026525152097546595480898904161106249973307643547648795536844748935816708470723016349575274744080947208854537633171821421822109286400000000000 : Int) = (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167 : Int) * 739155039352845555150172592896071273410335185833109939547259145840453046492859612983271796786286856510559360419317950417596076175472771293600638427734375 * (329210347995797752119296 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))) = N3.frac (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167) (737805712582026525152097546595480898904161106249973307643547648795536844748935816708470723016349575274744080947208854537633171821421822109286400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (737805712582026525152097546595480898904161106249973307643547648795536844748935816708470723016349575274744080947208854537633171821421822109286400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167 : Int) * (368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000 : Int) = (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167 : Int) * 1 * 737805712582026525152097546595480898904161106249973307643547648795536844748935816708470723016349575274744080947208854537633171821421822109286400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2)))) = N3.frac (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167) (368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G004082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G004082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G004082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G004082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197660269085 : Int) * 274877906944 - (299415067271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G004082F03LogUp - q11EdgeS001G004082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197660269084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299415067271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1197660269084 : Int) = (1 : Int) * 1099511627776 * (299415067271 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G004082F03LogUp - q11EdgeS001G004082F03LogDown) / q11EdgeS001G004082F03LogDown) = N3.frac (1) (1197660269084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28405519934408021218355755543926014607810202590623972344276584478628168522834028943276122836129458648077647116467540899698877115124740151207526400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((546488172477094062639779274383226119633967900819448098289592159249666026006831234428588182079455341669904616300622421692568797336 : Int) * 368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000 - (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167 : Int) * 6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625) * (28405519934408021218355755543926014607810202590623972344276584478628168522834028943276122836129458648077647116467540899698877115124740151207526400000000000 : Int) = (2428779079396417584955111562452496459307068022804102761946964664799464045607625544943317982728106975115672491888571632934166675052778766382079941756449797 : Int) * 6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 * 368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) = N3.frac (2428779079396417584955111562452496459307068022804102761946964664799464045607625544943317982728106975115672491888571632934166675052778766382079941756449797) (28405519934408021218355755543926014607810202590623972344276584478628168522834028943276122836129458648077647116467540899698877115124740151207526400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G004082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28405519934408021218355755543926014607810202590623972344276584478628168522834028943276122836129458648077647116467540899698877115124740151207526400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2428779079396417584955111562452496459307068022804102761946964664799464045607625544943317982728106975115672491888571632934166675052778766382079941756449797 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 28405519934408021218355755543926014607810202590623972344276584478628168522834028943276122836129458648077647116467540899698877115124740151207526400000000000) * (55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 : Int) = (197021112019077402760716205960655247108694598535219406422256755681312314787129759045597736993377342920013450464442055562690701969187451617916693962953747027609337 : Int) * 28405519934408021218355755543926014607810202590623972344276584478628168522834028943276122836129458648077647116467540899698877115124740151207526400000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) + ((q11EdgeS001G004082F03LogK : Rat) * L2.lo)) = N3.frac (197021112019077402760716205960655247108694598535219406422256755681312314787129759045597736993377342920013450464442055562690701969187451617916693962953747027609337) (55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((546488172477094062639779274383226119633967900819448098289592159249666026006831234428588182079455341669904616300622421692568797336 : Int) * 368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000 + (1168734618029427161715829075418351437050179034563604879007105519103607874946685232170003725894968628803006326037379061154614319261688167 : Int) * 6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625) * (5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000 : Int) = (485755815879283552988048547796855872708949127446044813534907197518923082540375097379786144903526545859249255942748093719428176961830836838537021611285503 : Int) * 6391392617345022562100530341881652415696387210206998754977934149250555957962949097311195437214914475266910697470002265720556640625 * 368902856291013262576048773297740449452080553124986653821773824397768422374467908354235361508174787637372040473604427268816585910710911054643200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) = N3.frac (485755815879283552988048547796855872708949127446044813534907197518923082540375097379786144903526545859249255942748093719428176961830836838537021611285503) (5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197660269084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((485755815879283552988048547796855872708949127446044813534907197518923082540375097379786144903526545859249255942748093719428176961830836838537021611285503 : Int) * 1197660269084 + (1 : Int) * 5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000) * (5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000 : Int) = (485755815884027055075854008819705827818268869514218223221922729679943623327972943525259796507506937925249684313033702183734273993206988527834941611285503 : Int) * 5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000 * 1197660269084 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) + ((q11EdgeS001G004082F03LogUp - q11EdgeS001G004082F03LogDown) / q11EdgeS001G004082F03LogDown)) = N3.frac (485755815884027055075854008819705827818268869514218223221922729679943623327972943525259796507506937925249684313033702183734273993206988527834941611285503) (5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G004082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((485755815884027055075854008819705827818268869514218223221922729679943623327972943525259796507506937925249684313033702183734273993206988527834941611285503 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000) * (55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 : Int) = (197021112019123726375103288150729608018608768657263583037885075987080623249539177200043287466860932488816099964163235584614320974061658416267454025210781048617223 : Int) * 5681103986881604243671151108785202921562040518124794468855316895725633704566805788655224567225891729615529423293508179939775423024948030241505280000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) + ((q11EdgeS001G004082F03LogUp - q11EdgeS001G004082F03LogDown) / q11EdgeS001G004082F03LogDown)) + ((q11EdgeS001G004082F03LogK : Rat) * L2.hi)) = N3.frac (197021112019123726375103288150729608018608768657263583037885075987080623249539177200043287466860932488816099964163235584614320974061658416267454025210781048617223) (55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904629314663 : Int) * 55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 ≤ (197021112019077402760716205960655247108694598535219406422256755681312314787129759045597736993377342920013450464442055562690701969187451617916693962953747027609337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40900648535939567598945633335381910169343953117874570306171889884088531125840485818434179007086007539019194607385873475116555025151643141473035325263738686144512 rfl
  have hInt114 : (197021112019077402760716205960655247108694598535219406422256755681312314787129759045597736993377342920013450464442055562690701969187451617916693962953747027609337 : Int) * 1099511627776 < ((3904629314663 : Int)+1) * 55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14578882585951098843155451711348587111535348816937875678743314175732110520319726961401998407229341383007459916964792344607814340326364966354164674736261313855487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) + ((q11EdgeS001G004082F03LogK : Rat) * L2.lo))) = N3.frac (3904629314663) 1099511627776 := root129_rdn_cert (3904629314663 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904629314665 : Int)-1) * 55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 < (197021112019123726375103288150729608018608768657263583037885075987080623249539177200043287466860932488816099964163235584614320974061658416267454025210781048617223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36354470073257372512604142831285100225441862414191264721283565642122951427153244898907093610465757357019244131804906445480580631163223292688412269455054678786047 rfl
  have hInt118 : (197021112019123726375103288150729608018608768657263583037885075987080623249539177200043287466860932488816099964163235584614320974061658416267454025210781048617223 : Int) * 1099511627776 ≤ (3904629314665 : Int) * 55479531121890666442101085046730497280879301934812445984915204059820641646160212779836177414315348922026654524350665819724369365478008107827200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19125061048633293929496942215445397055437439520621181263631638417697690219006967880929083803849591565007410392545759374243788734314784815138787730544945321213952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) + ((q11EdgeS001G004082F03LogUp - q11EdgeS001G004082F03LogDown) / q11EdgeS001G004082F03LogDown)) + ((q11EdgeS001G004082F03LogK : Rat) * L2.hi))) = N3.frac (3904629314665) 1099511627776 := root129_rup_cert (3904629314665 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G004082F03LogPositive.lo = N3.frac (3904629314663) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G004082F03LogPositive.hi = N3.frac (3904629314665) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904629314663 : Int) * 1099511627776 = (3904629314663 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) + ((q11EdgeS001G004082F03LogK : Rat) * L2.lo))) = q11EdgeS001G004082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904629314665 : Int) * 1099511627776 = (3904629314665 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F03LogY * q11EdgeS001G004082F03LogP6) / ((1 : Rat) - (q11EdgeS001G004082F03LogY ^ 2))))) + ((q11EdgeS001G004082F03LogUp - q11EdgeS001G004082F03LogDown) / q11EdgeS001G004082F03LogDown)) + ((q11EdgeS001G004082F03LogK : Rat) * L2.hi))) = q11EdgeS001G004082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G004082F03LogValue : QI := ⟨((3904629314663 : Rat) / 1099511627776), ((3904629314665 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082F03LogValue_exact : logI q11EdgeS001G004082F03LogArgument = q11EdgeS001G004082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082F03LogArgument q11EdgeS001G004082F03LogK q11EdgeS001G004082F03LogPositive q11EdgeS001G004082F03LogValue q11EdgeS001G004082F03LogK_exact q11EdgeS001G004082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F03LogArgument = N3.frac (3411896746023829276851098977664551850595321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (3411896746023829276851098977664551850595321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3411896746023829276851098977664551850595320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F03LogPositive.lo = N3.frac (3904629314663) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082F03LogPositive.hi = N3.frac (3904629314665) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G004082F03LogValue.lo = N3.frac (3904629314663) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082F03LogValue.hi = N3.frac (3904629314665) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904629314663 : Int) * 1099511627776 = (3904629314663 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082F03LogPositive.lo = q11EdgeS001G004082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904629314665 : Int) * 1099511627776 = (3904629314665 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G004082F03LogPositive.hi = q11EdgeS001G004082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082F03AtanMagnitude : Rat := ((615656803692583469287 : Rat) / 8144845862500000000)
def q11EdgeS001G004082F03AtanReduced : Rat := ((8144845862500000000 : Rat) / 615656803692583469287)
def q11EdgeS001G004082F03AtanRatio : Rat := ((8144845862500000000 : Rat) / 615656803692583469287)
def q11EdgeS001G004082F03AtanDown : Rat := ((227281475 : Rat) / 17179869184)
def q11EdgeS001G004082F03AtanUp : Rat := ((14546014401 : Rat) / 1099511627776)
def q11EdgeS001G004082F03AtanIndex : Nat := 0
theorem q11EdgeS001G004082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082F03AtanArgument = q11EdgeS001G004082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082F03AtanArgument = N3.frac (615656803692583469287) (8144845862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt5 : (0 : Int) * 8144845862500000000 ≤ (615656803692583469287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615656803692583469287 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082F03AtanMagnitude = N3.frac (615656803692583469287) (8144845862500000000) := rfl
  have hInt8 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (615656803692583469287 : Int) * 8144845862500000000 = (615656803692583469287 : Int) * 8144845862500000000 := rfl
  have hBridge11 : q11EdgeS001G004082F03AtanArgument = q11EdgeS001G004082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082F03AtanMagnitude = q11EdgeS001G004082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G004082F03AtanMagnitude = N3.frac (615656803692583469287) (8144845862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt5 : (1 : Int) * 8144845862500000000 < (615656803692583469287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607511957830083469286 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8144845862500000000 * (615656803692583469287 : Int) = (8144845862500000000 : Int) * 1 * (615656803692583469287 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082F03AtanMagnitude) = N3.frac (8144845862500000000) (615656803692583469287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082F03AtanReduced = N3.frac (8144845862500000000) (615656803692583469287) := rfl
  have hInt14 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8144845862500000000 : Int) * 615656803692583469287 = (8144845862500000000 : Int) * 615656803692583469287 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082F03AtanMagnitude) = q11EdgeS001G004082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082F03AtanIndex_exact : atIdx q11EdgeS001G004082F03AtanReduced = q11EdgeS001G004082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G004082F03AtanReduced = N3.frac (8144845862500000000) (615656803692583469287) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (615656803692583469287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615656803692583469286 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8144845862500000000 : Int) * 8 < (1 : Int) * 615656803692583469287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550498036792583469286 rfl
  have hBridge13 : q11EdgeS001G004082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082F03AtanIndex]
theorem q11EdgeS001G004082F03AtanRatio_exact : (q11EdgeS001G004082F03AtanReduced - (q11EdgeS001G004082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082F03AtanReduced * ((q11EdgeS001G004082F03AtanIndex : Rat) / 4)) = q11EdgeS001G004082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G004082F03AtanReduced = N3.frac (8144845862500000000) (615656803692583469287) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8144845862500000000 : Int) * 1 - (0 : Int) * 615656803692583469287) * (615656803692583469287 : Int) = (8144845862500000000 : Int) * 615656803692583469287 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082F03AtanReduced - ((q11EdgeS001G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8144845862500000000) (615656803692583469287) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8144845862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 615656803692583469287 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082F03AtanReduced * ((q11EdgeS001G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082F03AtanReduced * ((q11EdgeS001G004082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8144845862500000000 : Int) * 1 * (615656803692583469287 : Int) = (8144845862500000000 : Int) * 615656803692583469287 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F03AtanReduced - ((q11EdgeS001G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F03AtanReduced * ((q11EdgeS001G004082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8144845862500000000) (615656803692583469287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082F03AtanRatio = N3.frac (8144845862500000000) (615656803692583469287) := rfl
  have hInt35 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (615656803692583469287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8144845862500000000 : Int) * 615656803692583469287 = (8144845862500000000 : Int) * 615656803692583469287 := rfl
  have hBridge38 : ((q11EdgeS001G004082F03AtanReduced - ((q11EdgeS001G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F03AtanReduced * ((q11EdgeS001G004082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082F03AtanDown_exact : rdn q11EdgeS001G004082F03AtanRatio = q11EdgeS001G004082F03AtanDown := by
  have hBridge1 : q11EdgeS001G004082F03AtanRatio = N3.frac (8144845862500000000) (615656803692583469287) := rfl
  have hInt2 : 0 < (615656803692583469287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14546014400 : Int) * 615656803692583469287 ≤ (8144845862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291701359349340267200 rfl
  have hInt4 : (8144845862500000000 : Int) * 1099511627776 < ((14546014400 : Int)+1) * 615656803692583469287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323955444343243202086 rfl
  have hBridge5 : (rdn q11EdgeS001G004082F03AtanRatio) = N3.frac (14546014400) 1099511627776 := root129_rdn_cert (14546014400 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14546014400 : Int) * 17179869184 = (227281475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082F03AtanRatio) = q11EdgeS001G004082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082F03AtanUp_exact : rup q11EdgeS001G004082F03AtanRatio = q11EdgeS001G004082F03AtanUp := by
  have hBridge1 : q11EdgeS001G004082F03AtanRatio = N3.frac (8144845862500000000) (615656803692583469287) := rfl
  have hInt2 : 0 < (615656803692583469287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14546014401 : Int)-1) * 615656803692583469287 < (8144845862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291701359349340267199 rfl
  have hInt4 : (8144845862500000000 : Int) * 1099511627776 ≤ (14546014401 : Int) * 615656803692583469287 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323955444343243202087 rfl
  have hBridge5 : (rup q11EdgeS001G004082F03AtanRatio) = N3.frac (14546014401) 1099511627776 := root129_rup_cert (14546014401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F03AtanUp = N3.frac (14546014401) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14546014401 : Int) * 1099511627776 = (14546014401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082F03AtanRatio) = q11EdgeS001G004082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082F03AtanH0 : Rat := ((1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393 : Rat) / (693 * 2 ^ 340))
def q11EdgeS001G004082F03AtanH1 : Rat := ((1752771074610555879551842740812122160493054614718175073971076422381844524430228949151 : Rat) / (693 * 2 ^ 272))
def q11EdgeS001G004082F03AtanH2 : Rat := ((17815501863693022278567802798113607771637277022530920184401785213 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS001G004082F03AtanH3 : Rat := ((8622942501274397973544749482764599342080239 : Rat) / (693 * 2 ^ 136))
def q11EdgeS001G004082F03AtanH4 : Rat := ((3246162045152977503791 : Rat) / (99 * 2 ^ 68))
def q11EdgeS001G004082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F03AtanP1 : Rat := ((51656868878175625 : Rat) / (1 * 2 ^ 68))
def q11EdgeS001G004082F03AtanP2 : Rat := ((2668432102297029454077428344140625 : Rat) / (1 * 2 ^ 136))
def q11EdgeS001G004082F03AtanP3 : Rat := ((137842847218672176506147554230585273570908447265625 : Rat) / (1 * 2 ^ 204))
def q11EdgeS001G004082F03AtanP4 : Rat := ((7120529884569344265087715670808629818261923034413859057769775390625 : Rat) / (1 * 2 ^ 272))
def q11EdgeS001G004082F03AtanP5 : Rat := ((367824278590329635261054892662063232817482893660676849166104848462047672271728515625 : Rat) / (1 * 2 ^ 340))
def q11EdgeS001G004082F03AtanP6 : Rat := ((19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS001G004082F03AtanH6_exact : hsum (-q11EdgeS001G004082F03AtanDown ^ 2) 6 0 = q11EdgeS001G004082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge8 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (-51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082F03AtanH5_exact : hsum (-q11EdgeS001G004082F03AtanDown ^ 2) 5 1 = q11EdgeS001G004082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge8 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (-51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-51656868878175625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH6)) = q11EdgeS001G004082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F03AtanDown ^ 2) 5 0 q11EdgeS001G004082F03AtanH6 q11EdgeS001G004082F03AtanH5 q11EdgeS001G004082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d319d262d5109339 : q11EdgeS001G004082F03AtanH4 = N3.frac (3246162045152977503791) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanH4_exact : hsum (-q11EdgeS001G004082F03AtanDown ^ 2) 4 2 = q11EdgeS001G004082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge8 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (-51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F03AtanH4 = N3.frac (3246162045152977503791) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_d319d262d5109339
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51656868878175625 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-51656868878175625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH5) = N3.frac (-51656868878175625) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-51656868878175625 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246162045152977503791 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH5)) = N3.frac (3246162045152977503791) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246162045152977503791 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246162045152977503791 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH5)) = q11EdgeS001G004082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F03AtanDown ^ 2) 4 1 q11EdgeS001G004082F03AtanH5 q11EdgeS001G004082F03AtanH4 q11EdgeS001G004082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3167b9637aa944ce : q11EdgeS001G004082F03AtanH3 = N3.frac (8622942501274397973544749482764599342080239) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanH3_exact : hsum (-q11EdgeS001G004082F03AtanDown ^ 2) 3 3 = q11EdgeS001G004082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge8 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (-51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F03AtanH3 = N3.frac (8622942501274397973544749482764599342080239) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_3167b9637aa944ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F03AtanH4 = N3.frac (3246162045152977503791) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_d319d262d5109339
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51656868878175625 : Int) * (3246162045152977503791 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-167686567123777781573795426590601294375 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH4) = N3.frac (-167686567123777781573795426590601294375) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-167686567123777781573795426590601294375 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8622942501274397973544749482764599342080239 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH4)) = N3.frac (8622942501274397973544749482764599342080239) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8622942501274397973544749482764599342080239 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8622942501274397973544749482764599342080239 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH4)) = q11EdgeS001G004082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F03AtanDown ^ 2) 3 2 q11EdgeS001G004082F03AtanH4 q11EdgeS001G004082F03AtanH3 q11EdgeS001G004082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_99c8a948a7e93878 : q11EdgeS001G004082F03AtanH2 = N3.frac (17815501863693022278567802798113607771637277022530920184401785213) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanH2_exact : hsum (-q11EdgeS001G004082F03AtanDown ^ 2) 2 4 = q11EdgeS001G004082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge8 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (-51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F03AtanH2 = N3.frac (17815501863693022278567802798113607771637277022530920184401785213) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_99c8a948a7e93878
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F03AtanH3 = N3.frac (8622942501274397973544749482764599342080239) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_3167b9637aa944ce
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51656868878175625 : Int) * (8622942501274397973544749482764599342080239 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-445434210132379328294576353040633025781954506537354683974375 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH3) = N3.frac (-445434210132379328294576353040633025781954506537354683974375) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-445434210132379328294576353040633025781954506537354683974375 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17815501863693022278567802798113607771637277022530920184401785213 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH3)) = N3.frac (17815501863693022278567802798113607771637277022530920184401785213) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17815501863693022278567802798113607771637277022530920184401785213 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17815501863693022278567802798113607771637277022530920184401785213 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH3)) = q11EdgeS001G004082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F03AtanDown ^ 2) 2 3 q11EdgeS001G004082F03AtanH3 q11EdgeS001G004082F03AtanH2 q11EdgeS001G004082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_999b464c92513577 : q11EdgeS001G004082F03AtanH1 = N3.frac (1752771074610555879551842740812122160493054614718175073971076422381844524430228949151) (((693 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanH1_exact : hsum (-q11EdgeS001G004082F03AtanDown ^ 2) 1 5 = q11EdgeS001G004082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge8 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (-51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F03AtanH1 = N3.frac (1752771074610555879551842740812122160493054614718175073971076422381844524430228949151) (((693 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_999b464c92513577
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F03AtanH2 = N3.frac (17815501863693022278567802798113607771637277022530920184401785213) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_99c8a948a7e93878
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51656868878175625 : Int) * (17815501863693022278567802798113607771637277022530920184401785213 : Int) * (((693 * 2 ^ 272 : Nat) : Int) : Int) = (-184058608754336785640464173162477922554681457778947158488681718494889172908406625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH2) = N3.frac (-184058608754336785640464173162477922554681457778947158488681718494889172908406625) (((693 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 272 : Nat) : Int) + (-184058608754336785640464173162477922554681457778947158488681718494889172908406625 : Int) * 3) * (((693 * 2 ^ 272 : Nat) : Int) : Int) = (1752771074610555879551842740812122160493054614718175073971076422381844524430228949151 : Int) * 3 * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH2)) = N3.frac (1752771074610555879551842740812122160493054614718175073971076422381844524430228949151) (((693 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1752771074610555879551842740812122160493054614718175073971076422381844524430228949151 : Int) * ((693 * 2 ^ 272 : Nat) : Int) = (1752771074610555879551842740812122160493054614718175073971076422381844524430228949151 : Int) * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH2)) = q11EdgeS001G004082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F03AtanDown ^ 2) 1 4 q11EdgeS001G004082F03AtanH2 q11EdgeS001G004082F03AtanH1 q11EdgeS001G004082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_520c2765d5fb3c5d : q11EdgeS001G004082F03AtanH0 = N3.frac (1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393) (((693 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanH0_exact : hsum (-q11EdgeS001G004082F03AtanDown ^ 2) 0 6 = q11EdgeS001G004082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge8 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (-51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F03AtanH0 = N3.frac (1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393) (((693 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_520c2765d5fb3c5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F03AtanH1 = N3.frac (1752771074610555879551842740812122160493054614718175073971076422381844524430228949151) (((693 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_999b464c92513577
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51656868878175625 : Int) * (1752771074610555879551842740812122160493054614718175073971076422381844524430228949151 : Int) * (((693 * 2 ^ 340 : Nat) : Int) : Int) = (-90542665574616470404679980741754226058862923016626171436281725012862457342955415930415995381772644375 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH1) = N3.frac (-90542665574616470404679980741754226058862923016626171436281725012862457342955415930415995381772644375) (((693 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 340 : Nat) : Int) + (-90542665574616470404679980741754226058862923016626171436281725012862457342955415930415995381772644375 : Int) * 1) * (((693 * 2 ^ 340 : Nat) : Int) : Int) = (1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393 : Int) * 1 * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH1)) = N3.frac (1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393) (((693 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393 : Int) * ((693 * 2 ^ 340 : Nat) : Int) = (1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393 : Int) * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F03AtanDown ^ 2)) * q11EdgeS001G004082F03AtanH1)) = q11EdgeS001G004082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F03AtanDown ^ 2) 0 5 q11EdgeS001G004082F03AtanH1 q11EdgeS001G004082F03AtanH0 q11EdgeS001G004082F03AtanH1_exact hBridge33
theorem q11EdgeS001G004082F03AtanP0_exact : (q11EdgeS001G004082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_218d659396d25a9f : q11EdgeS001G004082F03AtanP1 = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanP1_exact : (q11EdgeS001G004082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G004082F03AtanP1 = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_218d659396d25a9f
  have hBridge2 : q11EdgeS001G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge10 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51656868878175625 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F03AtanP0 * (q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51656868878175625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (51656868878175625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F03AtanP0 * (q11EdgeS001G004082F03AtanDown ^ 2)) = q11EdgeS001G004082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03AtanDown ^ 2) 0 q11EdgeS001G004082F03AtanP0 q11EdgeS001G004082F03AtanP1 q11EdgeS001G004082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_040002129f297ab6 : q11EdgeS001G004082F03AtanP2 = N3.frac (2668432102297029454077428344140625) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanP2_exact : (q11EdgeS001G004082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G004082F03AtanP2 = N3.frac (2668432102297029454077428344140625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_040002129f297ab6
  have hBridge2 : q11EdgeS001G004082F03AtanP1 = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_218d659396d25a9f
  have hBridge3 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge10 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51656868878175625 : Int) * (51656868878175625 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (2668432102297029454077428344140625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F03AtanP1 * (q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (2668432102297029454077428344140625) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2668432102297029454077428344140625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (2668432102297029454077428344140625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F03AtanP1 * (q11EdgeS001G004082F03AtanDown ^ 2)) = q11EdgeS001G004082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03AtanDown ^ 2) 1 q11EdgeS001G004082F03AtanP1 q11EdgeS001G004082F03AtanP2 q11EdgeS001G004082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d62405f8179143b6 : q11EdgeS001G004082F03AtanP3 = N3.frac (137842847218672176506147554230585273570908447265625) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanP3_exact : (q11EdgeS001G004082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G004082F03AtanP3 = N3.frac (137842847218672176506147554230585273570908447265625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_d62405f8179143b6
  have hBridge2 : q11EdgeS001G004082F03AtanP2 = N3.frac (2668432102297029454077428344140625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_040002129f297ab6
  have hBridge3 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge10 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2668432102297029454077428344140625 : Int) * (51656868878175625 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (137842847218672176506147554230585273570908447265625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F03AtanP2 * (q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (137842847218672176506147554230585273570908447265625) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137842847218672176506147554230585273570908447265625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (137842847218672176506147554230585273570908447265625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F03AtanP2 * (q11EdgeS001G004082F03AtanDown ^ 2)) = q11EdgeS001G004082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03AtanDown ^ 2) 2 q11EdgeS001G004082F03AtanP2 q11EdgeS001G004082F03AtanP3 q11EdgeS001G004082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_400366b1a52cff7d : q11EdgeS001G004082F03AtanP4 = N3.frac (7120529884569344265087715670808629818261923034413859057769775390625) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanP4_exact : (q11EdgeS001G004082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G004082F03AtanP4 = N3.frac (7120529884569344265087715670808629818261923034413859057769775390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_400366b1a52cff7d
  have hBridge2 : q11EdgeS001G004082F03AtanP3 = N3.frac (137842847218672176506147554230585273570908447265625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_d62405f8179143b6
  have hBridge3 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge10 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137842847218672176506147554230585273570908447265625 : Int) * (51656868878175625 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (7120529884569344265087715670808629818261923034413859057769775390625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F03AtanP3 * (q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (7120529884569344265087715670808629818261923034413859057769775390625) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7120529884569344265087715670808629818261923034413859057769775390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (7120529884569344265087715670808629818261923034413859057769775390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F03AtanP3 * (q11EdgeS001G004082F03AtanDown ^ 2)) = q11EdgeS001G004082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03AtanDown ^ 2) 3 q11EdgeS001G004082F03AtanP3 q11EdgeS001G004082F03AtanP4 q11EdgeS001G004082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b6d67702ddf960f8 : q11EdgeS001G004082F03AtanP5 = N3.frac (367824278590329635261054892662063232817482893660676849166104848462047672271728515625) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanP5_exact : (q11EdgeS001G004082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G004082F03AtanP5 = N3.frac (367824278590329635261054892662063232817482893660676849166104848462047672271728515625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_b6d67702ddf960f8
  have hBridge2 : q11EdgeS001G004082F03AtanP4 = N3.frac (7120529884569344265087715670808629818261923034413859057769775390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_400366b1a52cff7d
  have hBridge3 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge10 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7120529884569344265087715670808629818261923034413859057769775390625 : Int) * (51656868878175625 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (367824278590329635261054892662063232817482893660676849166104848462047672271728515625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F03AtanP4 * (q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (367824278590329635261054892662063232817482893660676849166104848462047672271728515625) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367824278590329635261054892662063232817482893660676849166104848462047672271728515625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (367824278590329635261054892662063232817482893660676849166104848462047672271728515625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F03AtanP4 * (q11EdgeS001G004082F03AtanDown ^ 2)) = q11EdgeS001G004082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03AtanDown ^ 2) 4 q11EdgeS001G004082F03AtanP4 q11EdgeS001G004082F03AtanP5 q11EdgeS001G004082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8785e7b46cbb6fc9 : q11EdgeS001G004082F03AtanP6 = N3.frac (19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanP6_exact : (q11EdgeS001G004082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G004082F03AtanP6 = N3.frac (19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_8785e7b46cbb6fc9
  have hBridge2 : q11EdgeS001G004082F03AtanP5 = N3.frac (367824278590329635261054892662063232817482893660676849166104848462047672271728515625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_b6d67702ddf960f8
  have hBridge3 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227281475 : Int) * (227281475 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (51656868878175625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F03AtanDown ^ 2) = (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanDown) := pow_two q11EdgeS001G004082F03AtanDown
  have hBridge10 : (q11EdgeS001G004082F03AtanDown ^ 2) = N3.frac (51656868878175625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (367824278590329635261054892662063232817482893660676849166104848462047672271728515625 : Int) * (51656868878175625 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F03AtanP5 * (q11EdgeS001G004082F03AtanDown ^ 2)) = N3.frac (19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F03AtanP5 * (q11EdgeS001G004082F03AtanDown ^ 2)) = q11EdgeS001G004082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F03AtanDown ^ 2) 5 q11EdgeS001G004082F03AtanP5 q11EdgeS001G004082F03AtanP6 q11EdgeS001G004082F03AtanP5_exact hBridge19
def q11EdgeS001G004082F03AtanSeries : QI := ⟨((1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Rat) / (9009 * 2 ^ 442)), ((1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Rat) / (9009 * 2 ^ 442))⟩
def q11EdgeS001G004082F03AtanShifted : QI := ⟨((1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Rat) / (9009 * 2 ^ 442)), ((1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Rat) / (9009 * 2 ^ 442))⟩
def q11EdgeS001G004082F03AtanPositive : QI := ⟨((15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953 : Rat) / (859165191650390625 * 2 ^ 442)), ((15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS001G004082F03AtanValue : QI := ⟨((107035228769 : Rat) / 68719476736), ((856281830153 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_25a0bdf2d34c9948 : q11EdgeS001G004082F03AtanSeries.lo = N3.frac (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025) (((9009 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59995d2987e4f816 : q11EdgeS001G004082F03AtanSeries.hi = N3.frac (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311) (((9009 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanSeries_exact : atser q11EdgeS001G004082F03AtanRatio = q11EdgeS001G004082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082F03AtanRatio q11EdgeS001G004082F03AtanDown q11EdgeS001G004082F03AtanUp q11EdgeS001G004082F03AtanH0 q11EdgeS001G004082F03AtanP6 q11EdgeS001G004082F03AtanSeries
    q11EdgeS001G004082F03AtanDown_exact q11EdgeS001G004082F03AtanUp_exact q11EdgeS001G004082F03AtanH0_exact q11EdgeS001G004082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F03AtanDown = N3.frac (227281475) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G004082F03AtanUp = N3.frac (14546014401) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082F03AtanH0 = N3.frac (1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393) (((693 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_520c2765d5fb3c5d
  have hBridge7 : q11EdgeS001G004082F03AtanP6 = N3.frac (19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_8785e7b46cbb6fc9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (227281475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227281475 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (227281475 : Int) * (1552052563663643701445902820453190130512241466660595501514256165242894904270508579733017686841841958588393 : Int) * (((693 * 2 ^ 374 : Nat) : Int) : Int) = (352752795947004344339084425739261221318264746098783469962524874764248887112584989001875366066501932064858878919675 : Int) * 17179869184 * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanH0) = N3.frac (352752795947004344339084425739261221318264746098783469962524874764248887112584989001875366066501932064858878919675) (((693 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (227281475 : Int) * (19000650529350199786405304532397287548121275199101171855302818170638853729936943440496921539306640625 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (4318495878270244198998882561947440799936136906132633013501711085479600368049320162147715060412883758544921875 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanP6) = N3.frac (4318495878270244198998882561947440799936136906132633013501711085479600368049320162147715060412883758544921875) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4318495878270244198998882561947440799936136906132633013501711085479600368049320162147715060412883758544921875 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (4318495878270244198998882561947440799936136906132633013501711085479600368049320162147715060412883758544921875 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanP6) / (13 : Rat)) = N3.frac (4318495878270244198998882561947440799936136906132633013501711085479600368049320162147715060412883758544921875) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((352752795947004344339084425739261221318264746098783469962524874764248887112584989001875366066501932064858878919675 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (4318495878270244198998882561947440799936136906132633013501711085479600368049320162147715060412883758544921875 : Int) * ((693 * 2 ^ 374 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Int) * ((693 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanH0) - ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanP6) / (13 : Rat))) = N3.frac (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((352752795947004344339084425739261221318264746098783469962524874764248887112584989001875366066501932064858878919675 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (4318495878270244198998882561947440799936136906132633013501711085479600368049320162147715060412883758544921875 : Int) * ((693 * 2 ^ 374 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (1353485234008934442510637151170169465150224485388434617150448916405918212228457835148640813696214186473053302983126781135065847563377775 : Int) * ((693 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanH0) + ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanP6) / (13 : Rat))) = N3.frac (1353485234008934442510637151170169465150224485388434617150448916405918212228457835148640813696214186473053302983126781135065847563377775) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14546014401 : Int) * 17179869184 - (227281475 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS001G004082F03AtanUp - q11EdgeS001G004082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1353485234008934442510637151170169465150224485388434617150448916405918212228457835148640813696214186473053302983126781135065847563377775 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 442 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanH0) + ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F03AtanUp - q11EdgeS001G004082F03AtanDown)) = N3.frac (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082F03AtanSeries.lo = N3.frac (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_25a0bdf2d34c9948
  have hBridge52 : q11EdgeS001G004082F03AtanSeries.hi = N3.frac (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_59995d2987e4f816
  have hInt53 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) = (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanH0) - ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanP6) / (13 : Rat))) = q11EdgeS001G004082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) = (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanH0) + ((q11EdgeS001G004082F03AtanDown * q11EdgeS001G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F03AtanUp - q11EdgeS001G004082F03AtanDown)) = q11EdgeS001G004082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad0cfc02bc44e16a : q11EdgeS001G004082F03AtanShifted.lo = N3.frac (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025) (((9009 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3140fa31cdacd19 : q11EdgeS001G004082F03AtanShifted.hi = N3.frac (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311) (((9009 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanShifted_exact : atanS q11EdgeS001G004082F03AtanReduced = q11EdgeS001G004082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082F03AtanReduced q11EdgeS001G004082F03AtanRatio q11EdgeS001G004082F03AtanIndex q11EdgeS001G004082F03AtanSeries q11EdgeS001G004082F03AtanShifted
    q11EdgeS001G004082F03AtanIndex_exact q11EdgeS001G004082F03AtanRatio_exact q11EdgeS001G004082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F03AtanSeries.lo = N3.frac (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_25a0bdf2d34c9948
  have hBridge5 : q11EdgeS001G004082F03AtanSeries.hi = N3.frac (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_59995d2987e4f816
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) + (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Int) * 1) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Int) * 1 * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082F03AtanSeries.lo) = N3.frac (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) + (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Int) * 1) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Int) * 1 * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082F03AtanSeries.hi) = N3.frac (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082F03AtanShifted.lo = N3.frac (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ad0cfc02bc44e16a
  have hBridge17 : q11EdgeS001G004082F03AtanShifted.hi = N3.frac (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f3140fa31cdacd19
  have hInt18 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) = (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082F03AtanSeries.lo) = q11EdgeS001G004082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) = (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082F03AtanSeries.hi) = q11EdgeS001G004082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_292d62d10a10ba1a : q11EdgeS001G004082F03AtanPositive.lo = N3.frac (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_672b52455a88f496 : q11EdgeS001G004082F03AtanPositive.hi = N3.frac (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F03AtanPositive_exact : atanP q11EdgeS001G004082F03AtanMagnitude = q11EdgeS001G004082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082F03AtanMagnitude q11EdgeS001G004082F03AtanReduced q11EdgeS001G004082F03AtanShifted q11EdgeS001G004082F03AtanPositive
    q11EdgeS001G004082F03AtanReduced_exact q11EdgeS001G004082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F03AtanMagnitude = N3.frac (615656803692583469287) (8144845862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt7 : (1 : Int) * 8144845862500000000 < (615656803692583469287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607511957830083469286 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082F03AtanShifted.lo = N3.frac (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ad0cfc02bc44e16a
  have hBridge24 : q11EdgeS001G004082F03AtanShifted.hi = N3.frac (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f3140fa31cdacd19
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) - (1353485234101988399117376989107010168432525021291779895100842814914283852800756612855639702985888086423856349876750987840275776234675311 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953 : Int) * 100000000000000000000 * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F03AtanShifted.hi) = N3.frac (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) - (1353485234008934442510631165734882182591764672937203757997500204920166312399101121777076338970104070115308566250053048878176504301659025 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071 : Int) * 200000000000000000000 * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F03AtanShifted.lo) = N3.frac (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082F03AtanPositive.lo = N3.frac (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_292d62d10a10ba1a
  have hBridge46 : q11EdgeS001G004082F03AtanPositive.hi = N3.frac (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_672b52455a88f496
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F03AtanShifted.hi) = q11EdgeS001G004082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F03AtanShifted.lo) = q11EdgeS001G004082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082F03AtanValue_exact : atanI q11EdgeS001G004082F03AtanArgument = q11EdgeS001G004082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082F03AtanArgument q11EdgeS001G004082F03AtanMagnitude q11EdgeS001G004082F03AtanPositive q11EdgeS001G004082F03AtanValue
    q11EdgeS001G004082F03AtanMagnitude_exact q11EdgeS001G004082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F03AtanArgument = N3.frac (615656803692583469287) (8144845862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt7 : (0 : Int) * 8144845862500000000 ≤ (615656803692583469287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615656803692583469287 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F03AtanPositive.lo = N3.frac (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_292d62d10a10ba1a
  have hBridge10 : q11EdgeS001G004082F03AtanPositive.hi = N3.frac (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_672b52455a88f496
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712563660304 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5368559445479985200821532539466148313158716217870796180069204149486750762671930754361608650671914529415810727210769547090560984057058473099884681494528 rfl
  have hInt13 : (15197832539773860827061101798766926879989487367723415462539893613162305194652943268822691239757629198312407932354782186180534093918996515336067621749953 : Int) * 1099511627776 < ((1712563660304 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4388855114806898029624535189028008360379901599340427072161596843387125550617475979219301280809411040537078889801451069552887526816541526900115318505471 rfl
  have hBridge14 : (rdn q11EdgeS001G004082F03AtanPositive.lo) = N3.frac (1712563660304) 1099511627776 := root129_rdn_cert (1712563660304 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712563660306 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5368559499122566649532083630315070196919666261721126500552923095415648385297453426860799480750176236689147436536332639270340543507381221083260540420095 rfl
  have hInt17 : (15197832539782735143955472388964537442252324886804364347361686606308164085381723415438077177493184052139132422925074283367962123082874631778354688523071 : Int) * 1099511627776 ≤ (1712563660306 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4388855061164316580913984098179086476618951555490096751677877897458227927991953306720110450731149333263742180475887977373107967366218778916739459579904 rfl
  have hBridge18 : (rup q11EdgeS001G004082F03AtanPositive.hi) = N3.frac (1712563660306) 1099511627776 := root129_rup_cert (1712563660306 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082F03AtanValue.lo = N3.frac (107035228769) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G004082F03AtanValue.hi = N3.frac (856281830153) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712563660304 : Int) * 68719476736 = (107035228769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082F03AtanPositive.lo) = q11EdgeS001G004082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712563660306 : Int) * 549755813888 = (856281830153 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082F03AtanPositive.hi) = q11EdgeS001G004082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082F03 : EV := ⟨⟨((5168207243225 : Rat) / 1099511627776), ((161506476351 : Rat) / 34359738368)⟩, ⟨((3904629314663 : Rat) / 2199023255552), ((3904629314665 : Rat) / 2199023255552)⟩, ⟨((107035228769 : Rat) / 68719476736), ((856281830153 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G004082F03AtU_exact : edge q11EdgeS001G004082F03U q11EdgeS001G004082Y = q11EdgeS001G004082F03 := by
  refine q11Edge082_exact q11EdgeS001G004082F03U q11EdgeS001G004082Y q11EdgeS001G004082F03LogArgument q11EdgeS001G004082F03AtanArgument q11EdgeS001G004082F03LogValue q11EdgeS001G004082F03AtanValue q11EdgeS001G004082F03
    q11EdgeS001G004082F03LogArgument_exact q11EdgeS001G004082F03AtanArgument_exact q11EdgeS001G004082F03LogValue_exact q11EdgeS001G004082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F03U = N3.frac (1846970411077750407861) (312864323564914445000) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (312864323564914445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312864323564914444999 rfl
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (1846970411077750407861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846970411077750407861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082F03LogValue.lo = N3.frac (3904629314663) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082F03LogValue.hi = N3.frac (3904629314665) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904629314663 : Int) * (2199023255552 : Int) = (3904629314663 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.lo) = N3.frac (3904629314663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904629314665 : Int) * (2199023255552 : Int) = (3904629314665 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.hi) = N3.frac (3904629314665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082F03AtanValue.lo = N3.frac (107035228769) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G004082F03AtanValue.hi = N3.frac (856281830153) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904629314663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705606059111 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705606059111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1846970411077750407861 : Int) * (1705606059111 : Int) * (687995923351792473248251248640000 : Int) = (3150203924132945531367073125071571 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.lo) - (1 : Rat))) = N3.frac (3150203924132945531367073125071571) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134374203779646967431299072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (107035228769 : Int) * (134374203779646967431299072 : Int) = (16345977003392449092421875 : Int) * 62572864712982889 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082F03AtanValue.lo) = N3.frac (16345977003392449092421875) (134374203779646967431299072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134374203779646967431299072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3150203924132945531367073125071571 : Int) * 134374203779646967431299072 + (16345977003392449092421875 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (3233895326390314870720273125071571 : Int) * 687995923351792473248251248640000 * 134374203779646967431299072 := rfl
  have hBridge57 : ((q11EdgeS001G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F03AtanValue.lo)) = N3.frac (3233895326390314870720273125071571) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904629314665 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705606059113 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705606059113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1846970411077750407861 : Int) * (1705606059113 : Int) * (687995923351792473248251248640000 : Int) = (3150203924136639472189228625887293 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.hi) - (1 : Rat))) = N3.frac (3150203924136639472189228625887293) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (856281830153 : Int) * (1074993630237175739450392576 : Int) = (130767816027292308599296875 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082F03AtanValue.hi) = N3.frac (130767816027292308599296875) (1074993630237175739450392576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3150203924136639472189228625887293 : Int) * 1074993630237175739450392576 + (130767816027292308599296875 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (3233895326394106549692778625887293 : Int) * 687995923351792473248251248640000 * 1074993630237175739450392576 := rfl
  have hBridge77 : ((q11EdgeS001G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F03AtanValue.hi)) = N3.frac (3233895326394106549692778625887293) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5168207243225 : Int) * 687995923351792473248251248640000 ≤ (3233895326390314870720273125071571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608133798177358524851036247556096 rfl
  have hInt80 : (3233895326390314870720273125071571 : Int) * 1099511627776 < ((5168207243225 : Int)+1) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79862125174433948397215001083903 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F03AtanValue.lo))) = N3.frac (5168207243225) 1099511627776 := root129_rdn_cert (5168207243225 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5168207243232 : Int)-1) * 687995923351792473248251248640000 < (3233895326394106549692778625887293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649153377130158036370120788410367 rfl
  have hInt84 : (3233895326394106549692778625887293 : Int) * 1099511627776 ≤ (5168207243232 : Int) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38842546221634436878130460229632 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F03AtanValue.hi))) = N3.frac (5168207243232) 1099511627776 := root129_rup_cert (5168207243232 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082F03.g.lo = N3.frac (5168207243225) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5168207243225 : Int) * 1099511627776 = (5168207243225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F03AtanValue.lo))) = q11EdgeS001G004082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082F03.g.hi = N3.frac (161506476351) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5168207243232 : Int) * 34359738368 = (161506476351 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F03AtanValue.hi))) = q11EdgeS001G004082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082F03.l.lo = N3.frac (3904629314663) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904629314663 : Int) * 2199023255552 = (3904629314663 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.lo) = q11EdgeS001G004082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082F03.l.hi = N3.frac (3904629314665) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904629314665 : Int) * 2199023255552 = (3904629314665 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F03LogValue.hi) = q11EdgeS001G004082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082F03.a.lo = N3.frac (107035228769) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107035228769 : Int) * 68719476736 = (107035228769 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G004082F03AtanValue.lo = q11EdgeS001G004082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082F03.a.hi = N3.frac (856281830153) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856281830153 : Int) * 549755813888 = (856281830153 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G004082F03AtanValue.hi = q11EdgeS001G004082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082F03_exact : edge (q11EdgeS001G004082X + frequencyEdge 3) q11EdgeS001G004082Y = q11EdgeS001G004082F03 := by
  rw [q11EdgeS001G004082F03U_exact]
  exact q11EdgeS001G004082F03AtU_exact

end Li2Lean.P0.Q11Data
end
