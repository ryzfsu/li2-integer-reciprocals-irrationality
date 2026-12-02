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
def q11EdgeS001G004082P08U : Rat := ((360864874144406794111 : Rat) / 312864323564914445000)
def q11EdgeS001G004082P08LogArgument : Rat := ((130820504018373505464229486213416744280321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082P08AtanArgument : Rat := ((360864874144406794111 : Rat) / 24434537587500000000)
theorem q11EdgeS001G004082P08U_exact : q11EdgeS001G004082X - pinnedEdge 8 = q11EdgeS001G004082P08U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (40 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (360864874144406794111 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 8) = N3.frac (360864874144406794111) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P08U = N3.frac (360864874144406794111) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (360864874144406794111 : Int) * 312864323564914445000 = (360864874144406794111 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 8) = q11EdgeS001G004082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P08LogArgument_exact : q11EdgeS001G004082P08U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P08LogArgument := by
  have hBridge1 : q11EdgeS001G004082P08U = N3.frac (360864874144406794111) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (360864874144406794111 : Int) * (360864874144406794111 : Int) * (97884084959731480094819800169658025000000 : Int) = (130223457391258555144073236213416744280321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082P08U * q11EdgeS001G004082P08U) = N3.frac (130223457391258555144073236213416744280321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08U ^ 2) = (q11EdgeS001G004082P08U * q11EdgeS001G004082P08U) := pow_two q11EdgeS001G004082P08U
  have hBridge8 : (q11EdgeS001G004082P08U ^ 2) = N3.frac (130223457391258555144073236213416744280321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((130223457391258555144073236213416744280321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (130820504018373505464229486213416744280321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P08U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (130820504018373505464229486213416744280321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P08LogArgument = N3.frac (130820504018373505464229486213416744280321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130820504018373505464229486213416744280321 : Int) * 97884084959731480094819800169658025000000 = (130820504018373505464229486213416744280321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082P08U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P08AtanArgument_exact : q11EdgeS001G004082P08U / q11EdgeS001G004082Y = q11EdgeS001G004082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P08U = N3.frac (360864874144406794111) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (360864874144406794111 : Int) * 62572864712982889 * (24434537587500000000 : Int) = (360864874144406794111 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P08U / q11EdgeS001G004082Y) = N3.frac (360864874144406794111) (24434537587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P08AtanArgument = N3.frac (360864874144406794111) (24434537587500000000) := rfl
  have hInt10 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (360864874144406794111 : Int) * 24434537587500000000 = (360864874144406794111 : Int) * 24434537587500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082P08U / q11EdgeS001G004082Y) = q11EdgeS001G004082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P08LogK : Int := 1
def q11EdgeS001G004082P08LogDown : Rat := ((367369898229 : Rat) / 549755813888)
def q11EdgeS001G004082P08LogUp : Rat := ((734739796459 : Rat) / 1099511627776)
def q11EdgeS001G004082P08LogY : Rat := ((-182385915659 : Rat) / 917125712117)
theorem q11EdgeS001G004082P08LogK_exact : logRed q11EdgeS001G004082P08LogArgument = q11EdgeS001G004082P08LogK := by
  have hBridge1 : q11EdgeS001G004082P08LogArgument = N3.frac (130820504018373505464229486213416744280321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4406933668631723672717374768085282185919 : Int) * 130820504018373505464229486213416744280321 + (5889795914658805515948859500190295869815 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P08LogArgument.num = (130820504018373505464229486213416744280321 : Int) ∧ q11EdgeS001G004082P08LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (-4406933668631723672717374768085282185919) (5889795914658805515948859500190295869815) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130820504018373505464229486213416744280321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (130820504018373505464229486213416744280321 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 130820504018373505464229486213416744280321 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130820504018373505464229486213416744280321 : Int) * 1 * (97884084959731480094819800169658025000000 : Int) = (130820504018373505464229486213416744280321 : Int) * 97884084959731480094819800169658025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P08LogArgument / pow2z (0 : Int)) = N3.frac (130820504018373505464229486213416744280321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt41 : (4 : Int) * 97884084959731480094819800169658025000000 < (130820504018373505464229486213416744280321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925172216194596013409257961618132840962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G004082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130820504018373505464229486213416744280321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G004082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G004082P08LogDown_exact : rdn (q11EdgeS001G004082P08LogArgument / pow2z q11EdgeS001G004082P08LogK) = q11EdgeS001G004082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogArgument = N3.frac (130820504018373505464229486213416744280321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195768169919462960189639600339316050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130820504018373505464229486213416744280321 : Int) * 1 * (195768169919462960189639600339316050000000 : Int) = (130820504018373505464229486213416744280321 : Int) * 97884084959731480094819800169658025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P08LogArgument / pow2z q11EdgeS001G004082P08LogK) = N3.frac (130820504018373505464229486213416744280321) (195768169919462960189639600339316050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195768169919462960189639600339316050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734739796458 : Int) * 195768169919462960189639600339316050000000 ≤ (130820504018373505464229486213416744280321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137228382520235894444452722377529453796096 rfl
  have hInt18 : (130820504018373505464229486213416744280321 : Int) * 1099511627776 < ((734739796458 : Int)+1) * 195768169919462960189639600339316050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58539787399227065745186877961786596203903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P08LogArgument / pow2z q11EdgeS001G004082P08LogK)) = N3.frac (734739796458) 1099511627776 := root129_rdn_cert (734739796458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P08LogDown = N3.frac (367369898229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734739796458 : Int) * 549755813888 = (367369898229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P08LogArgument / pow2z q11EdgeS001G004082P08LogK)) = q11EdgeS001G004082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P08LogUp_exact : rup (q11EdgeS001G004082P08LogArgument / pow2z q11EdgeS001G004082P08LogK) = q11EdgeS001G004082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogArgument = N3.frac (130820504018373505464229486213416744280321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195768169919462960189639600339316050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130820504018373505464229486213416744280321 : Int) * 1 * (195768169919462960189639600339316050000000 : Int) = (130820504018373505464229486213416744280321 : Int) * 97884084959731480094819800169658025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P08LogArgument / pow2z q11EdgeS001G004082P08LogK) = N3.frac (130820504018373505464229486213416744280321) (195768169919462960189639600339316050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195768169919462960189639600339316050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734739796459 : Int)-1) * 195768169919462960189639600339316050000000 < (130820504018373505464229486213416744280321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137228382520235894444452722377529453796095 rfl
  have hInt18 : (130820504018373505464229486213416744280321 : Int) * 1099511627776 ≤ (734739796459 : Int) * 195768169919462960189639600339316050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58539787399227065745186877961786596203904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P08LogArgument / pow2z q11EdgeS001G004082P08LogK)) = N3.frac (734739796459) 1099511627776 := root129_rup_cert (734739796459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P08LogUp = N3.frac (734739796459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734739796459 : Int) * 1099511627776 = (734739796459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P08LogArgument / pow2z q11EdgeS001G004082P08LogK)) = q11EdgeS001G004082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P08LogY_exact : logCoordinate q11EdgeS001G004082P08LogDown = q11EdgeS001G004082P08LogY := by
  have hBridge1 : q11EdgeS001G004082P08LogDown = N3.frac (367369898229) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367369898229 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182385915659 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P08LogDown - (1 : Rat)) = N3.frac (-182385915659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367369898229 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917125712117 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P08LogDown + (1 : Rat)) = N3.frac (917125712117) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182385915659 : Int) * 549755813888 * (917125712117 : Int) = (-182385915659 : Int) * 549755813888 * (917125712117 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P08LogDown - (1 : Rat)) / (q11EdgeS001G004082P08LogDown + (1 : Rat))) = N3.frac (-182385915659) (917125712117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P08LogDown = ((q11EdgeS001G004082P08LogDown - (1 : Rat)) / (q11EdgeS001G004082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P08LogDown = N3.frac (-182385915659) (917125712117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt23 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182385915659 : Int) * 917125712117 = (-182385915659 : Int) * 917125712117 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P08LogDown = q11EdgeS001G004082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P08LogH0 : Rat := ((1478487501105266583679721219432424863053461159705318748136642719014886539853141918047446854586661527526982879921492958323852 : Rat) / 1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785)
def q11EdgeS001G004082P08LogH1 : Rat := ((592231033147423184108165484577306645662985057658714436104727266721045846723944009209735955020655107 : Rat) / 1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065)
def q11EdgeS001G004082P08LogH2 : Rat := ((424407726719822709885864321775176859550734550985300304591204041233101712992 : Rat) / 2061942046567125860590792138887829683100651976690321802027007773734994489585)
def q11EdgeS001G004082P08LogH3 : Rat := ((72264866397784704145825673121816344146133532954815 : Rat) / 490285118937499546737781523355920474618542008415653)
def q11EdgeS001G004082P08LogH4 : Rat := ((9551696890164204719477108 : Rat) / 83270837610785321701547211)
def q11EdgeS001G004082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P08LogP1 : Rat := ((33264622230771861404281 : Rat) / 841119571826114360621689)
def q11EdgeS001G004082P08LogP2 : Rat := ((1106535092155961528955245309560678637325126961 : Rat) / 707482134108945954888573626776220021094577212721)
def q11EdgeS001G004082P08LogP3 : Rat := ((36808471825660388233227148013120589620489870012638073027684073920041 : Rat) / 595077069716342239708742320025347671890520050992877864942859386359305769)
def q11EdgeS001G004082P08LogP4 : Rat := ((1224419910172602273606230063508645852170314490829676848900153025002113149796571854769095521 : Rat) / 500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841)
def q11EdgeS001G004082P08LogP5 : Rat := ((40729865763727231198845783505081810730152080359184884526113579235268546043932285256738824446151826685839287325401 : Rat) / 421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449)
def q11EdgeS001G004082P08LogP6 : Rat := ((1354863598140434593978042125550692780785457576326853333182074787181215331236605994797634237793069393584336664384156590796294260461441681 : Rat) / 354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361)
theorem q11EdgeS001G004082P08LogH6_exact : hsum (q11EdgeS001G004082P08LogY ^ 2) 6 0 = q11EdgeS001G004082P08LogH6 := by
  have hBridge1 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt2 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge6 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge8 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P08LogH5_exact : hsum (q11EdgeS001G004082P08LogY ^ 2) 5 1 = q11EdgeS001G004082P08LogH5 := by
  have hBridge1 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt2 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge6 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge8 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33264622230771861404281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841119571826114360621689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH6)) = q11EdgeS001G004082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 5 0 q11EdgeS001G004082P08LogH6 q11EdgeS001G004082P08LogH5 q11EdgeS001G004082P08LogH6_exact hBridge32
theorem q11EdgeS001G004082P08LogH4_exact : hsum (q11EdgeS001G004082P08LogY ^ 2) 4 2 = q11EdgeS001G004082P08LogH4 := by
  have hBridge1 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt2 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge6 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge8 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogH4 = N3.frac (9551696890164204719477108) (83270837610785321701547211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9252315290087257966838579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33264622230771861404281 : Int) * (1 : Int) * (9252315290087257966838579 : Int) = (33264622230771861404281 : Int) * 841119571826114360621689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH5) = N3.frac (33264622230771861404281) (9252315290087257966838579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9252315290087257966838579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83270837610785321701547211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9252315290087257966838579 + (33264622230771861404281 : Int) * 9) * (83270837610785321701547211 : Int) = (9551696890164204719477108 : Int) * 9 * 9252315290087257966838579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH5)) = N3.frac (9551696890164204719477108) (83270837610785321701547211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83270837610785321701547211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83270837610785321701547211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9551696890164204719477108 : Int) * 83270837610785321701547211 = (9551696890164204719477108 : Int) * 83270837610785321701547211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH5)) = q11EdgeS001G004082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 4 1 q11EdgeS001G004082P08LogH5 q11EdgeS001G004082P08LogH4 q11EdgeS001G004082P08LogH5_exact hBridge32
theorem q11EdgeS001G004082P08LogH3_exact : hsum (q11EdgeS001G004082P08LogY ^ 2) 3 3 = q11EdgeS001G004082P08LogH3 := by
  have hBridge1 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt2 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge6 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge8 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogH3 = N3.frac (72264866397784704145825673121816344146133532954815) (490285118937499546737781523355920474618542008415653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P08LogH4 = N3.frac (9551696890164204719477108) (83270837610785321701547211) := rfl
  have hInt19 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83270837610785321701547211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70040731276785649533968789050845782088363144059379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33264622230771861404281 : Int) * (9551696890164204719477108 : Int) * (70040731276785649533968789050845782088363144059379 : Int) = (317733588714150658836697724424366008252912699348 : Int) * 841119571826114360621689 * 83270837610785321701547211 := rfl
  have hBridge23 : ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH4) = N3.frac (317733588714150658836697724424366008252912699348) (70040731276785649533968789050845782088363144059379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70040731276785649533968789050845782088363144059379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490285118937499546737781523355920474618542008415653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70040731276785649533968789050845782088363144059379 + (317733588714150658836697724424366008252912699348 : Int) * 7) * (490285118937499546737781523355920474618542008415653 : Int) = (72264866397784704145825673121816344146133532954815 : Int) * 7 * 70040731276785649533968789050845782088363144059379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH4)) = N3.frac (72264866397784704145825673121816344146133532954815) (490285118937499546737781523355920474618542008415653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490285118937499546737781523355920474618542008415653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490285118937499546737781523355920474618542008415653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72264866397784704145825673121816344146133532954815 : Int) * 490285118937499546737781523355920474618542008415653 = (72264866397784704145825673121816344146133532954815 : Int) * 490285118937499546737781523355920474618542008415653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH4)) = q11EdgeS001G004082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 3 2 q11EdgeS001G004082P08LogH4 q11EdgeS001G004082P08LogH3 q11EdgeS001G004082P08LogH4_exact hBridge32
theorem q11EdgeS001G004082P08LogH2_exact : hsum (q11EdgeS001G004082P08LogY ^ 2) 2 4 = q11EdgeS001G004082P08LogH2 := by
  have hBridge1 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt2 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge6 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge8 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogH2 = N3.frac (424407726719822709885864321775176859550734550985300304591204041233101712992) (2061942046567125860590792138887829683100651976690321802027007773734994489585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P08LogH3 = N3.frac (72264866397784704145825673121816344146133532954815) (490285118937499546737781523355920474618542008415653) := rfl
  have hInt19 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490285118937499546737781523355920474618542008415653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (412388409313425172118158427777565936620130395338064360405401554746998897917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33264622230771861404281 : Int) * (72264866397784704145825673121816344146133532954815 : Int) * (412388409313425172118158427777565936620130395338064360405401554746998897917 : Int) = (2403863481279507553541178799522184586120831129447188837160497297220563015 : Int) * 841119571826114360621689 * 490285118937499546737781523355920474618542008415653 := rfl
  have hBridge23 : ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH3) = N3.frac (2403863481279507553541178799522184586120831129447188837160497297220563015) (412388409313425172118158427777565936620130395338064360405401554746998897917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (412388409313425172118158427777565936620130395338064360405401554746998897917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2061942046567125860590792138887829683100651976690321802027007773734994489585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 412388409313425172118158427777565936620130395338064360405401554746998897917 + (2403863481279507553541178799522184586120831129447188837160497297220563015 : Int) * 5) * (2061942046567125860590792138887829683100651976690321802027007773734994489585 : Int) = (424407726719822709885864321775176859550734550985300304591204041233101712992 : Int) * 5 * 412388409313425172118158427777565936620130395338064360405401554746998897917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH3)) = N3.frac (424407726719822709885864321775176859550734550985300304591204041233101712992) (2061942046567125860590792138887829683100651976690321802027007773734994489585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2061942046567125860590792138887829683100651976690321802027007773734994489585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2061942046567125860590792138887829683100651976690321802027007773734994489585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (424407726719822709885864321775176859550734550985300304591204041233101712992 : Int) * 2061942046567125860590792138887829683100651976690321802027007773734994489585 = (424407726719822709885864321775176859550734550985300304591204041233101712992 : Int) * 2061942046567125860590792138887829683100651976690321802027007773734994489585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH3)) = q11EdgeS001G004082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 2 3 q11EdgeS001G004082P08LogH3 q11EdgeS001G004082P08LogH2 q11EdgeS001G004082P08LogH3_exact hBridge32
theorem q11EdgeS001G004082P08LogH1_exact : hsum (q11EdgeS001G004082P08LogY ^ 2) 1 5 = q11EdgeS001G004082P08LogH1 := by
  have hBridge1 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt2 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge6 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge8 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogH1 = N3.frac (592231033147423184108165484577306645662985057658714436104727266721045846723944009209735955020655107) (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P08LogH2 = N3.frac (424407726719822709885864321775176859550734550985300304591204041233101712992) (2061942046567125860590792138887829683100651976690321802027007773734994489585) := rfl
  have hInt19 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2061942046567125860590792138887829683100651976690321802027007773734994489585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33264622230771861404281 : Int) * (424407726719822709885864321775176859550734550985300304591204041233101712992 : Int) * (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 : Int) = (14117762701155563440861832323578279321029776015114654392618916897758735636751547127211311742118752 : Int) * 841119571826114360621689 * 2061942046567125860590792138887829683100651976690321802027007773734994489585 := rfl
  have hBridge23 : ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH2) = N3.frac (14117762701155563440861832323578279321029776015114654392618916897758735636751547127211311742118752) (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 + (14117762701155563440861832323578279321029776015114654392618916897758735636751547127211311742118752 : Int) * 3) * (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 : Int) = (592231033147423184108165484577306645662985057658714436104727266721045846723944009209735955020655107 : Int) * 3 * 1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH2)) = N3.frac (592231033147423184108165484577306645662985057658714436104727266721045846723944009209735955020655107) (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592231033147423184108165484577306645662985057658714436104727266721045846723944009209735955020655107 : Int) * 1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 = (592231033147423184108165484577306645662985057658714436104727266721045846723944009209735955020655107 : Int) * 1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH2)) = q11EdgeS001G004082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 1 4 q11EdgeS001G004082P08LogH2 q11EdgeS001G004082P08LogH1 q11EdgeS001G004082P08LogH2_exact hBridge32
theorem q11EdgeS001G004082P08LogH0_exact : hsum (q11EdgeS001G004082P08LogY ^ 2) 0 6 = q11EdgeS001G004082P08LogH0 := by
  have hBridge1 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt2 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge6 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge8 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P08LogH0 = N3.frac (1478487501105266583679721219432424863053461159705318748136642719014886539853141918047446854586661527526982879921492958323852) (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P08LogH1 = N3.frac (592231033147423184108165484577306645662985057658714436104727266721045846723944009209735955020655107) (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065) := rfl
  have hInt19 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33264622230771861404281 : Int) * (592231033147423184108165484577306645662985057658714436104727266721045846723944009209735955020655107 : Int) * (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 : Int) = (19700341590988760394205821820971301812372240592378089309338000323345002717456297847582833488105807972774688113249594313067 : Int) * 841119571826114360621689 * 1734339811338802862001910956761185099025865844930799345136325049469861333261577386247573929835609065 := rfl
  have hBridge23 : ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH1) = N3.frac (19700341590988760394205821820971301812372240592378089309338000323345002717456297847582833488105807972774688113249594313067) (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 + (19700341590988760394205821820971301812372240592378089309338000323345002717456297847582833488105807972774688113249594313067 : Int) * 1) * (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 : Int) = (1478487501105266583679721219432424863053461159705318748136642719014886539853141918047446854586661527526982879921492958323852 : Int) * 1 * 1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH1)) = N3.frac (1478487501105266583679721219432424863053461159705318748136642719014886539853141918047446854586661527526982879921492958323852) (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1478487501105266583679721219432424863053461159705318748136642719014886539853141918047446854586661527526982879921492958323852 : Int) * 1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 = (1478487501105266583679721219432424863053461159705318748136642719014886539853141918047446854586661527526982879921492958323852 : Int) * 1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P08LogY ^ 2) * q11EdgeS001G004082P08LogH1)) = q11EdgeS001G004082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 0 5 q11EdgeS001G004082P08LogH1 q11EdgeS001G004082P08LogH0 q11EdgeS001G004082P08LogH1_exact hBridge32
theorem q11EdgeS001G004082P08LogP0_exact : (q11EdgeS001G004082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P08LogP0 := by
  have hBridge1 : q11EdgeS001G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P08LogP1_exact : (q11EdgeS001G004082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P08LogP1 := by
  have hBridge1 : q11EdgeS001G004082P08LogP1 = N3.frac (33264622230771861404281) (841119571826114360621689) := rfl
  have hBridge2 : q11EdgeS001G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt4 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge8 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge10 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33264622230771861404281 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 1 * 841119571826114360621689 := rfl
  have hBridge15 : (q11EdgeS001G004082P08LogP0 * (q11EdgeS001G004082P08LogY ^ 2)) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33264622230771861404281 : Int) * 841119571826114360621689 = (33264622230771861404281 : Int) * 841119571826114360621689 := rfl
  have hBridge19 : (q11EdgeS001G004082P08LogP0 * (q11EdgeS001G004082P08LogY ^ 2)) = q11EdgeS001G004082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 0 q11EdgeS001G004082P08LogP0 q11EdgeS001G004082P08LogP1 q11EdgeS001G004082P08LogP0_exact hBridge19
theorem q11EdgeS001G004082P08LogP2_exact : (q11EdgeS001G004082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P08LogP2 := by
  have hBridge1 : q11EdgeS001G004082P08LogP2 = N3.frac (1106535092155961528955245309560678637325126961) (707482134108945954888573626776220021094577212721) := rfl
  have hBridge2 : q11EdgeS001G004082P08LogP1 = N3.frac (33264622230771861404281) (841119571826114360621689) := rfl
  have hBridge3 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt4 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge8 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge10 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge9.trans hBridge8
  have hInt11 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707482134108945954888573626776220021094577212721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33264622230771861404281 : Int) * (33264622230771861404281 : Int) * (707482134108945954888573626776220021094577212721 : Int) = (1106535092155961528955245309560678637325126961 : Int) * 841119571826114360621689 * 841119571826114360621689 := rfl
  have hBridge15 : (q11EdgeS001G004082P08LogP1 * (q11EdgeS001G004082P08LogY ^ 2)) = N3.frac (1106535092155961528955245309560678637325126961) (707482134108945954888573626776220021094577212721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707482134108945954888573626776220021094577212721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707482134108945954888573626776220021094577212721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1106535092155961528955245309560678637325126961 : Int) * 707482134108945954888573626776220021094577212721 = (1106535092155961528955245309560678637325126961 : Int) * 707482134108945954888573626776220021094577212721 := rfl
  have hBridge19 : (q11EdgeS001G004082P08LogP1 * (q11EdgeS001G004082P08LogY ^ 2)) = q11EdgeS001G004082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 1 q11EdgeS001G004082P08LogP1 q11EdgeS001G004082P08LogP2 q11EdgeS001G004082P08LogP1_exact hBridge19
theorem q11EdgeS001G004082P08LogP3_exact : (q11EdgeS001G004082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P08LogP3 := by
  have hBridge1 : q11EdgeS001G004082P08LogP3 = N3.frac (36808471825660388233227148013120589620489870012638073027684073920041) (595077069716342239708742320025347671890520050992877864942859386359305769) := rfl
  have hBridge2 : q11EdgeS001G004082P08LogP2 = N3.frac (1106535092155961528955245309560678637325126961) (707482134108945954888573626776220021094577212721) := rfl
  have hBridge3 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt4 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge8 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge10 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge9.trans hBridge8
  have hInt11 : (707482134108945954888573626776220021094577212721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595077069716342239708742320025347671890520050992877864942859386359305769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1106535092155961528955245309560678637325126961 : Int) * (33264622230771861404281 : Int) * (595077069716342239708742320025347671890520050992877864942859386359305769 : Int) = (36808471825660388233227148013120589620489870012638073027684073920041 : Int) * 707482134108945954888573626776220021094577212721 * 841119571826114360621689 := rfl
  have hBridge15 : (q11EdgeS001G004082P08LogP2 * (q11EdgeS001G004082P08LogY ^ 2)) = N3.frac (36808471825660388233227148013120589620489870012638073027684073920041) (595077069716342239708742320025347671890520050992877864942859386359305769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595077069716342239708742320025347671890520050992877864942859386359305769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595077069716342239708742320025347671890520050992877864942859386359305769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36808471825660388233227148013120589620489870012638073027684073920041 : Int) * 595077069716342239708742320025347671890520050992877864942859386359305769 = (36808471825660388233227148013120589620489870012638073027684073920041 : Int) * 595077069716342239708742320025347671890520050992877864942859386359305769 := rfl
  have hBridge19 : (q11EdgeS001G004082P08LogP2 * (q11EdgeS001G004082P08LogY ^ 2)) = q11EdgeS001G004082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 2 q11EdgeS001G004082P08LogP2 q11EdgeS001G004082P08LogP3 q11EdgeS001G004082P08LogP2_exact hBridge19
theorem q11EdgeS001G004082P08LogP4_exact : (q11EdgeS001G004082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P08LogP4 := by
  have hBridge1 : q11EdgeS001G004082P08LogP4 = N3.frac (1224419910172602273606230063508645852170314490829676848900153025002113149796571854769095521) (500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841) := rfl
  have hBridge2 : q11EdgeS001G004082P08LogP3 = N3.frac (36808471825660388233227148013120589620489870012638073027684073920041) (595077069716342239708742320025347671890520050992877864942859386359305769) := rfl
  have hBridge3 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt4 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge8 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge10 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge9.trans hBridge8
  have hInt11 : (595077069716342239708742320025347671890520050992877864942859386359305769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36808471825660388233227148013120589620489870012638073027684073920041 : Int) * (33264622230771861404281 : Int) * (500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841 : Int) = (1224419910172602273606230063508645852170314490829676848900153025002113149796571854769095521 : Int) * 595077069716342239708742320025347671890520050992877864942859386359305769 * 841119571826114360621689 := rfl
  have hBridge15 : (q11EdgeS001G004082P08LogP3 * (q11EdgeS001G004082P08LogY ^ 2)) = N3.frac (1224419910172602273606230063508645852170314490829676848900153025002113149796571854769095521) (500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1224419910172602273606230063508645852170314490829676848900153025002113149796571854769095521 : Int) * 500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841 = (1224419910172602273606230063508645852170314490829676848900153025002113149796571854769095521 : Int) * 500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841 := rfl
  have hBridge19 : (q11EdgeS001G004082P08LogP3 * (q11EdgeS001G004082P08LogY ^ 2)) = q11EdgeS001G004082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 3 q11EdgeS001G004082P08LogP3 q11EdgeS001G004082P08LogP4 q11EdgeS001G004082P08LogP3_exact hBridge19
theorem q11EdgeS001G004082P08LogP5_exact : (q11EdgeS001G004082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P08LogP5 := by
  have hBridge1 : q11EdgeS001G004082P08LogP5 = N3.frac (40729865763727231198845783505081810730152080359184884526113579235268546043932285256738824446151826685839287325401) (421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449) := rfl
  have hBridge2 : q11EdgeS001G004082P08LogP4 = N3.frac (1224419910172602273606230063508645852170314490829676848900153025002113149796571854769095521) (500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841) := rfl
  have hBridge3 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt4 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge8 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge10 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge9.trans hBridge8
  have hInt11 : (500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224419910172602273606230063508645852170314490829676848900153025002113149796571854769095521 : Int) * (33264622230771861404281 : Int) * (421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449 : Int) = (40729865763727231198845783505081810730152080359184884526113579235268546043932285256738824446151826685839287325401 : Int) * 500530970083348589322340824462102481681346564193592884599228008505010485789777023448073284223841 * 841119571826114360621689 := rfl
  have hBridge15 : (q11EdgeS001G004082P08LogP4 * (q11EdgeS001G004082P08LogY ^ 2)) = N3.frac (40729865763727231198845783505081810730152080359184884526113579235268546043932285256738824446151826685839287325401) (421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40729865763727231198845783505081810730152080359184884526113579235268546043932285256738824446151826685839287325401 : Int) * 421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449 = (40729865763727231198845783505081810730152080359184884526113579235268546043932285256738824446151826685839287325401 : Int) * 421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449 := rfl
  have hBridge19 : (q11EdgeS001G004082P08LogP4 * (q11EdgeS001G004082P08LogY ^ 2)) = q11EdgeS001G004082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 4 q11EdgeS001G004082P08LogP4 q11EdgeS001G004082P08LogP5 q11EdgeS001G004082P08LogP4_exact hBridge19
theorem q11EdgeS001G004082P08LogP6_exact : (q11EdgeS001G004082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P08LogP6 := by
  have hBridge1 : q11EdgeS001G004082P08LogP6 = N3.frac (1354863598140434593978042125550692780785457576326853333182074787181215331236605994797634237793069393584336664384156590796294260461441681) (354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361) := rfl
  have hBridge2 : q11EdgeS001G004082P08LogP5 = N3.frac (40729865763727231198845783505081810730152080359184884526113579235268546043932285256738824446151826685839287325401) (421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449) := rfl
  have hBridge3 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hInt4 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge8 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge10 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge9.trans hBridge8
  have hInt11 : (421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40729865763727231198845783505081810730152080359184884526113579235268546043932285256738824446151826685839287325401 : Int) * (33264622230771861404281 : Int) * (354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361 : Int) = (1354863598140434593978042125550692780785457576326853333182074787181215331236605994797634237793069393584336664384156590796294260461441681 : Int) * 421006395242215822016021759772425270199448461504456178593738735553114440731799601789282545771588952252296736452595487449 * 841119571826114360621689 := rfl
  have hBridge15 : (q11EdgeS001G004082P08LogP5 * (q11EdgeS001G004082P08LogY ^ 2)) = N3.frac (1354863598140434593978042125550692780785457576326853333182074787181215331236605994797634237793069393584336664384156590796294260461441681) (354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1354863598140434593978042125550692780785457576326853333182074787181215331236605994797634237793069393584336664384156590796294260461441681 : Int) * 354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361 = (1354863598140434593978042125550692780785457576326853333182074787181215331236605994797634237793069393584336664384156590796294260461441681 : Int) * 354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361 := rfl
  have hBridge19 : (q11EdgeS001G004082P08LogP5 * (q11EdgeS001G004082P08LogY ^ 2)) = q11EdgeS001G004082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08LogY ^ 2) 5 q11EdgeS001G004082P08LogP5 q11EdgeS001G004082P08LogP6 q11EdgeS001G004082P08LogP5_exact hBridge19
def q11EdgeS001G004082P08LogPositive : QI := ⟨((318904784369 : Rat) / 1099511627776), ((19931549241 : Rat) / 68719476736)⟩
theorem q11EdgeS001G004082P08LogPositive_exact : logPos q11EdgeS001G004082P08LogArgument q11EdgeS001G004082P08LogK = q11EdgeS001G004082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P08LogArgument q11EdgeS001G004082P08LogK q11EdgeS001G004082P08LogDown q11EdgeS001G004082P08LogUp q11EdgeS001G004082P08LogY q11EdgeS001G004082P08LogH0 q11EdgeS001G004082P08LogP6 q11EdgeS001G004082P08LogPositive
    q11EdgeS001G004082P08LogDown_exact q11EdgeS001G004082P08LogUp_exact q11EdgeS001G004082P08LogY_exact q11EdgeS001G004082P08LogH0_exact q11EdgeS001G004082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P08LogDown = N3.frac (367369898229) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G004082P08LogUp = N3.frac (734739796459) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P08LogY = N3.frac (-182385915659) (917125712117) := rfl
  have hBridge7 : q11EdgeS001G004082P08LogH0 = N3.frac (1478487501105266583679721219432424863053461159705318748136642719014886539853141918047446854586661527526982879921492958323852) (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785) := rfl
  have hBridge8 : q11EdgeS001G004082P08LogP6 = N3.frac (1354863598140434593978042125550692780785457576326853333182074787181215331236605994797634237793069393584336664384156590796294260461441681) (354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367369898229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367369898228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917125712117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917125712116 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182385915659 : Int) * 1 < (0 : Int) * 917125712117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182385915658 rfl
  have hBridge16 : q11EdgeS001G004082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082P08LogY) = N3.frac (182385915659) (917125712117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182385915659) (917125712117))
  have hInt18 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182385915659 : Int) * (1478487501105266583679721219432424863053461159705318748136642719014886539853141918047446854586661527526982879921492958323852 : Int) * (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 : Int) = (-269655296679470820411720700196034872922723192282046594491361182357665532023109484111159131980927686665916406384098339238216472879998468 : Int) * 917125712117 * 1458787159514277823285515397611453561241088919112940658827304718691541537135685620199864021098555719554208191808243364010785 := rfl
  have hBridge22 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0) = N3.frac (-269655296679470820411720700196034872922723192282046594491361182357665532023109484111159131980927686665916406384098339238216472879998468) (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-269655296679470820411720700196034872922723192282046594491361182357665532023109484111159131980927686665916406384098339238216472879998468 : Int) * (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 : Int) = (-539310593358941640823441400392069745845446384564093188982722364715331064046218968222318263961855373331832812768196678476432945759996936 : Int) * 1 * 1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) = N3.frac (-539310593358941640823441400392069745845446384564093188982722364715331064046218968222318263961855373331832812768196678476432945759996936) (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324769547995705089638596027745325274897981272591483466925828390474555165714831398044567857083290978167202964121815692074435455972936772133334250049745751237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182385915659 : Int) * (1354863598140434593978042125550692780785457576326853333182074787181215331236605994797634237793069393584336664384156590796294260461441681 : Int) * (324769547995705089638596027745325274897981272591483466925828390474555165714831398044567857083290978167202964121815692074435455972936772133334250049745751237 : Int) = (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779 : Int) * 917125712117 * 354116718902188442326693791344825038893508573927041927460828276245774098844669430094160890521706531302835504800877219341041461620296303636681361 := rfl
  have hBridge32 : ((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) = N3.frac (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779) (324769547995705089638596027745325274897981272591483466925828390474555165714831398044567857083290978167202964121815692074435455972936772133334250049745751237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917125712117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182385915659 : Int) * (-182385915659 : Int) * (841119571826114360621689 : Int) = (33264622230771861404281 : Int) * 917125712117 * 917125712117 := rfl
  have hBridge37 : (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) = N3.frac (33264622230771861404281) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082P08LogY ^ 2) = (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogY) := pow_two q11EdgeS001G004082P08LogY
  have hBridge39 : (q11EdgeS001G004082P08LogY ^ 2) = N3.frac (33264622230771861404281) (841119571826114360621689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841119571826114360621689 - (33264622230771861404281 : Int) * 1) * (841119571826114360621689 : Int) = (807854949595342499217408 : Int) * 1 * 841119571826114360621689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2)) = N3.frac (807854949595342499217408) (841119571826114360621689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324769547995705089638596027745325274897981272591483466925828390474555165714831398044567857083290978167202964121815692074435455972936772133334250049745751237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841119571826114360621689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311925552102611013607818659651921012815676222239409180759212592295195006750142023777990602504194489397106594263530405119373001252852409527531527892279230464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807854949595342499217408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779 : Int) * 841119571826114360621689 * (311925552102611013607818659651921012815676222239409180759212592295195006750142023777990602504194489397106594263530405119373001252852409527531527892279230464 : Int) = (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779 : Int) * 324769547995705089638596027745325274897981272591483466925828390474555165714831398044567857083290978167202964121815692074435455972936772133334250049745751237 * (807854949595342499217408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))) = N3.frac (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779) (311925552102611013607818659651921012815676222239409180759212592295195006750142023777990602504194489397106594263530405119373001252852409527531527892279230464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (311925552102611013607818659651921012815676222239409180759212592295195006750142023777990602504194489397106594263530405119373001252852409527531527892279230464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779 : Int) * (155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232 : Int) = (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779 : Int) * 1 * 311925552102611013607818659651921012815676222239409180759212592295195006750142023777990602504194489397106594263530405119373001252852409527531527892279230464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2)))) = N3.frac (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779) (155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G004082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G004082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G004082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734739796459 : Int) * 549755813888 - (367369898229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G004082P08LogUp - q11EdgeS001G004082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734739796458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367369898229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734739796458 : Int) = (1 : Int) * 1099511627776 * (367369898229 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082P08LogUp - q11EdgeS001G004082P08LogDown) / q11EdgeS001G004082P08LogDown) = N3.frac (1) (734739796458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-539310593358941640823441400392069745845446384564093188982722364715331064046218968222318263961855373331832812768196678476432945759996936 : Int) * 155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232 - (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779 : Int) * 1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845) * (60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320 : Int) = (-24204707440371153187198599999430368650216263126719079567554486533705919557155912870407125441871980286630925136882647408785314524358059355806330793866435251131 : Int) * 1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 * 155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) = N3.frac (-24204707440371153187198599999430368650216263126719079567554486533705919557155912870407125441871980286630925136882647408785314524358059355806330793866435251131) (60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5726401212668668758345135877894858833982245710476519326796381379778388862552865941740340326505416794676114978383026407764368318669709094433767234732032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24204707440371153187198599999430368650216263126719079567554486533705919557155912870407125441871980286630925136882647408785314524358059355806330793866435251131 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320) * (5726401212668668758345135877894858833982245710476519326796381379778388862552865941740340326505416794676114978383026407764368318669709094433767234732032000000000000000000000 : Int) = (1660898073115416253116311569381315201108483919311600593625033119345858182763902173753702233734789538532474177462663426607445719835644277576535296078337551285855730104348469 : Int) * 60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) + ((q11EdgeS001G004082P08LogK : Rat) * L2.lo)) = N3.frac (1660898073115416253116311569381315201108483919311600593625033119345858182763902173753702233734789538532474177462663426607445719835644277576535296078337551285855730104348469) (5726401212668668758345135877894858833982245710476519326796381379778388862552865941740340326505416794676114978383026407764368318669709094433767234732032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-539310593358941640823441400392069745845446384564093188982722364715331064046218968222318263961855373331832812768196678476432945759996936 : Int) * 155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232 + (247108037939890573094885100408637742445356641289672027042608918225463513752037369140575110866857504713007102573830173144821900638266280852413182779 : Int) * 1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845) * (60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320 : Int) = (-24204707250097963973482858716368841335565201443794465774507025710897052523549007281338351203629144919150646507867178426936081202845195864341294537508284511301 : Int) * 1337891212496667720509708993645772748228709345261973513676954982253734392710050474878837090216580026936356529696210121129230842393181845 * 155962776051305506803909329825960506407838111119704590379606296147597503375071011888995301252097244698553297131765202559686500626426204763765763946139615232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) = N3.frac (-24204707250097963973482858716368841335565201443794465774507025710897052523549007281338351203629144919150646507867178426936081202845195864341294537508284511301) (60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734739796458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20015222926584206706501697327664931655672557593695422432049474672275012933134113192421063660685813069647673131909867661826434247058029611349939706421250621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24204707250097963973482858716368841335565201443794465774507025710897052523549007281338351203629144919150646507867178426936081202845195864341294537508284511301 : Int) * 734739796458 + (1 : Int) * 60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320) * (20015222926584206706501697327664931655672557593695422432049474672275012933134113192421063660685813069647673131909867661826434247058029611349939706421250621440 : Int) = (-8068235750005413418108371101042328120077001769502852864966331242684625897265282488313091467401767714430994108737197192417194355150974052284605751802762968087 : Int) * 60045668779752620119505091982994794967017672781086267296148424016825038799402339577263190982057439208943019395729602985479302741174088834049819119263751864320 * 734739796458 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) + ((q11EdgeS001G004082P08LogUp - q11EdgeS001G004082P08LogDown) / q11EdgeS001G004082P08LogDown)) = N3.frac (-8068235750005413418108371101042328120077001769502852864966331242684625897265282488313091467401767714430994108737197192417194355150974052284605751802762968087) (20015222926584206706501697327664931655672557593695422432049474672275012933134113192421063660685813069647673131909867661826434247058029611349939706421250621440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20015222926584206706501697327664931655672557593695422432049474672275012933134113192421063660685813069647673131909867661826434247058029611349939706421250621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1908800404222889586115045292631619611327415236825506442265460459926129620850955313913446775501805598225371659461008802588122772889903031477922411577344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8068235750005413418108371101042328120077001769502852864966331242684625897265282488313091467401767714430994108737197192417194355150974052284605751802762968087 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 20015222926584206706501697327664931655672557593695422432049474672275012933134113192421063660685813069647673131909867661826434247058029611349939706421250621440) * (1908800404222889586115045292631619611327415236825506442265460459926129620850955313913446775501805598225371659461008802588122772889903031477922411577344000000000000000000000 : Int) = (553632697089691799901657980818397413675945893985567881527968653359259097771791734280404943239624857409079311139552145733069245323329675737346763210478121359355430590891417 : Int) * 20015222926584206706501697327664931655672557593695422432049474672275012933134113192421063660685813069647673131909867661826434247058029611349939706421250621440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) + ((q11EdgeS001G004082P08LogUp - q11EdgeS001G004082P08LogDown) / q11EdgeS001G004082P08LogDown)) + ((q11EdgeS001G004082P08LogK : Rat) * L2.hi)) = N3.frac (553632697089691799901657980818397413675945893985567881527968653359259097771791734280404943239624857409079311139552145733069245323329675737346763210478121359355430590891417) (1908800404222889586115045292631619611327415236825506442265460459926129620850955313913446775501805598225371659461008802588122772889903031477922411577344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5726401212668668758345135877894858833982245710476519326796381379778388862552865941740340326505416794676114978383026407764368318669709094433767234732032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318904784369 : Int) * 5726401212668668758345135877894858833982245710476519326796381379778388862552865941740340326505416794676114978383026407764368318669709094433767234732032000000000000000000000 ≤ (1660898073115416253116311569381315201108483919311600593625033119345858182763902173753702233734789538532474177462663426607445719835644277576535296078337551285855730104348469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4671266561380039887565567905719115811928609906967006146161609635734493743890578707260667175958962722769624795846006751194635131517101668854957769089307692129111486123474944 rfl
  have hInt115 : (1660898073115416253116311569381315201108483919311600593625033119345858182763902173753702233734789538532474177462663426607445719835644277576535296078337551285855730104348469 : Int) * 1099511627776 < ((318904784369 : Int)+1) * 5726401212668668758345135877894858833982245710476519326796381379778388862552865941740340326505416794676114978383026407764368318669709094433767234732032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1055134651288628870779567972175743022053635803509513180634771744043895118662287234479673150546454071906490182537019656569733187152607425578809465642724307870888513876525055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) + ((q11EdgeS001G004082P08LogK : Rat) * L2.lo))) = N3.frac (318904784369) 1099511627776 := root129_rdn_cert (318904784369 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1908800404222889586115045292631619611327415236825506442265460459926129620850955313913446775501805598225371659461008802588122772889903031477922411577344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318904787856 : Int)-1) * 1908800404222889586115045292631619611327415236825506442265460459926129620850955313913446775501805598225371659461008802588122772889903031477922411577344000000000000000000000 < (553632697089691799901657980818397413675945893985567881527968653359259097771791734280404943239624857409079311139552145733069245323329675737346763210478121359355430590891417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 865319184923970540454478143080802627242554046958262559108565403694375377057425388599688321935173773591433416947670886829215673268158872694746670702243335136407424537198591 rfl
  have hInt119 : (553632697089691799901657980818397413675945893985567881527968653359259097771791734280404943239624857409079311139552145733069245323329675737346763210478121359355430590891417 : Int) * 1099511627776 ≤ (318904787856 : Int) * 1908800404222889586115045292631619611327415236825506442265460459926129620850955313913446775501805598225371659461008802588122772889903031477922411577344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1043481219298919045660567149550816984084861189867243883156895056231754243793529925313758453566631824633938242513337915758907099621744158783175740875100664863592575462801408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) + ((q11EdgeS001G004082P08LogUp - q11EdgeS001G004082P08LogDown) / q11EdgeS001G004082P08LogDown)) + ((q11EdgeS001G004082P08LogK : Rat) * L2.hi))) = N3.frac (318904787856) 1099511627776 := root129_rup_cert (318904787856 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082P08LogPositive.lo = N3.frac (318904784369) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G004082P08LogPositive.hi = N3.frac (19931549241) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318904784369 : Int) * 1099511627776 = (318904784369 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) + ((q11EdgeS001G004082P08LogK : Rat) * L2.lo))) = q11EdgeS001G004082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318904787856 : Int) * 68719476736 = (19931549241 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082P08LogY * q11EdgeS001G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P08LogY) * q11EdgeS001G004082P08LogP6) / ((1 : Rat) - (q11EdgeS001G004082P08LogY ^ 2))))) + ((q11EdgeS001G004082P08LogUp - q11EdgeS001G004082P08LogDown) / q11EdgeS001G004082P08LogDown)) + ((q11EdgeS001G004082P08LogK : Rat) * L2.hi))) = q11EdgeS001G004082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082P08LogValue : QI := ⟨((318904784369 : Rat) / 1099511627776), ((19931549241 : Rat) / 68719476736)⟩
theorem q11EdgeS001G004082P08LogValue_exact : logI q11EdgeS001G004082P08LogArgument = q11EdgeS001G004082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P08LogArgument q11EdgeS001G004082P08LogK q11EdgeS001G004082P08LogPositive q11EdgeS001G004082P08LogValue q11EdgeS001G004082P08LogK_exact q11EdgeS001G004082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P08LogArgument = N3.frac (130820504018373505464229486213416744280321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (130820504018373505464229486213416744280321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130820504018373505464229486213416744280320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P08LogPositive.lo = N3.frac (318904784369) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082P08LogPositive.hi = N3.frac (19931549241) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G004082P08LogValue.lo = N3.frac (318904784369) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082P08LogValue.hi = N3.frac (19931549241) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318904784369 : Int) * 1099511627776 = (318904784369 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082P08LogPositive.lo = q11EdgeS001G004082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19931549241 : Int) * 68719476736 = (19931549241 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G004082P08LogPositive.hi = q11EdgeS001G004082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P08AtanMagnitude : Rat := ((360864874144406794111 : Rat) / 24434537587500000000)
def q11EdgeS001G004082P08AtanReduced : Rat := ((24434537587500000000 : Rat) / 360864874144406794111)
def q11EdgeS001G004082P08AtanRatio : Rat := ((24434537587500000000 : Rat) / 360864874144406794111)
def q11EdgeS001G004082P08AtanDown : Rat := ((74449080865 : Rat) / 1099511627776)
def q11EdgeS001G004082P08AtanUp : Rat := ((37224540433 : Rat) / 549755813888)
def q11EdgeS001G004082P08AtanIndex : Nat := 0
theorem q11EdgeS001G004082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P08AtanArgument = q11EdgeS001G004082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P08AtanArgument = N3.frac (360864874144406794111) (24434537587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (0 : Int) * 24434537587500000000 ≤ (360864874144406794111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360864874144406794111 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P08AtanMagnitude = N3.frac (360864874144406794111) (24434537587500000000) := rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360864874144406794111 : Int) * 24434537587500000000 = (360864874144406794111 : Int) * 24434537587500000000 := rfl
  have hBridge11 : q11EdgeS001G004082P08AtanArgument = q11EdgeS001G004082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P08AtanMagnitude = q11EdgeS001G004082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P08AtanMagnitude = N3.frac (360864874144406794111) (24434537587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (1 : Int) * 24434537587500000000 < (360864874144406794111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336430336556906794110 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24434537587500000000 * (360864874144406794111 : Int) = (24434537587500000000 : Int) * 1 * (360864874144406794111 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P08AtanMagnitude) = N3.frac (24434537587500000000) (360864874144406794111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P08AtanReduced = N3.frac (24434537587500000000) (360864874144406794111) := rfl
  have hInt14 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24434537587500000000 : Int) * 360864874144406794111 = (24434537587500000000 : Int) * 360864874144406794111 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P08AtanMagnitude) = q11EdgeS001G004082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P08AtanIndex_exact : atIdx q11EdgeS001G004082P08AtanReduced = q11EdgeS001G004082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P08AtanReduced = N3.frac (24434537587500000000) (360864874144406794111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (360864874144406794111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360864874144406794110 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24434537587500000000 : Int) * 8 < (1 : Int) * 360864874144406794111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165388573444406794110 rfl
  have hBridge13 : q11EdgeS001G004082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P08AtanIndex]
theorem q11EdgeS001G004082P08AtanRatio_exact : (q11EdgeS001G004082P08AtanReduced - (q11EdgeS001G004082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P08AtanReduced * ((q11EdgeS001G004082P08AtanIndex : Rat) / 4)) = q11EdgeS001G004082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P08AtanReduced = N3.frac (24434537587500000000) (360864874144406794111) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24434537587500000000 : Int) * 1 - (0 : Int) * 360864874144406794111) * (360864874144406794111 : Int) = (24434537587500000000 : Int) * 360864874144406794111 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P08AtanReduced - ((q11EdgeS001G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (24434537587500000000) (360864874144406794111) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24434537587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 360864874144406794111 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P08AtanReduced * ((q11EdgeS001G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P08AtanReduced * ((q11EdgeS001G004082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24434537587500000000 : Int) * 1 * (360864874144406794111 : Int) = (24434537587500000000 : Int) * 360864874144406794111 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P08AtanReduced - ((q11EdgeS001G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P08AtanReduced * ((q11EdgeS001G004082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24434537587500000000) (360864874144406794111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P08AtanRatio = N3.frac (24434537587500000000) (360864874144406794111) := rfl
  have hInt35 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (360864874144406794111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24434537587500000000 : Int) * 360864874144406794111 = (24434537587500000000 : Int) * 360864874144406794111 := rfl
  have hBridge38 : ((q11EdgeS001G004082P08AtanReduced - ((q11EdgeS001G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P08AtanReduced * ((q11EdgeS001G004082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P08AtanDown_exact : rdn q11EdgeS001G004082P08AtanRatio = q11EdgeS001G004082P08AtanDown := by
  have hBridge1 : q11EdgeS001G004082P08AtanRatio = N3.frac (24434537587500000000) (360864874144406794111) := rfl
  have hInt2 : 0 < (360864874144406794111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74449080865 : Int) * 360864874144406794111 ≤ (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270991928174755213985 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 < ((74449080865 : Int)+1) * 360864874144406794111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89872945969651580125 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P08AtanRatio) = N3.frac (74449080865) 1099511627776 := root129_rdn_cert (74449080865 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74449080865 : Int) * 1099511627776 = (74449080865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P08AtanRatio) = q11EdgeS001G004082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P08AtanUp_exact : rup q11EdgeS001G004082P08AtanRatio = q11EdgeS001G004082P08AtanUp := by
  have hBridge1 : q11EdgeS001G004082P08AtanRatio = N3.frac (24434537587500000000) (360864874144406794111) := rfl
  have hInt2 : 0 < (360864874144406794111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74449080866 : Int)-1) * 360864874144406794111 < (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270991928174755213984 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 ≤ (74449080866 : Int) * 360864874144406794111 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89872945969651580126 rfl
  have hBridge5 : (rup q11EdgeS001G004082P08AtanRatio) = N3.frac (74449080866) 1099511627776 := root129_rup_cert (74449080866 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P08AtanUp = N3.frac (37224540433) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74449080866 : Int) * 549755813888 = (37224540433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P08AtanRatio) = q11EdgeS001G004082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P08AtanH0 : Rat := ((1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G004082P08AtanH1 : Rat := ((492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G004082P08AtanH2 : Rat := ((1220429456612666692947759779713392863618289456675799072987036525265601845893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G004082P08AtanH3 : Rat := ((144174645814248679139956853288397123642978688548799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G004082P08AtanH4 : Rat := ((13248300024986131139433911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G004082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P08AtanP1 : Rat := ((5542665641643309148225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082P08AtanP2 : Rat := ((30721142415053235906229213934639975020650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082P08AtanP3 : Rat := ((170277020535946523802850978554833710839963027805245655354063890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082P08AtanP4 : Rat := ((943788591285982967938721367900866394381910139903435298203382190018674267895198312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082P08AtanP5 : Rat := ((5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082P08AtanP6 : Rat := ((28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082P08AtanH6_exact : hsum (-q11EdgeS001G004082P08AtanDown ^ 2) 6 0 = q11EdgeS001G004082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge8 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (-5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P08AtanH5_exact : hsum (-q11EdgeS001G004082P08AtanDown ^ 2) 5 1 = q11EdgeS001G004082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge8 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (-5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5542665641643309148225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH6)) = q11EdgeS001G004082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P08AtanDown ^ 2) 5 0 q11EdgeS001G004082P08AtanH6 q11EdgeS001G004082P08AtanH5 q11EdgeS001G004082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2cfc653e54560f15 : q11EdgeS001G004082P08AtanH4 = N3.frac (13248300024986131139433911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanH4_exact : hsum (-q11EdgeS001G004082P08AtanDown ^ 2) 4 2 = q11EdgeS001G004082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge8 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (-5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P08AtanH4 = N3.frac (13248300024986131139433911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cfc653e54560f15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5542665641643309148225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5542665641643309148225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH5) = N3.frac (-5542665641643309148225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5542665641643309148225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248300024986131139433911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH5)) = N3.frac (13248300024986131139433911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248300024986131139433911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248300024986131139433911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH5)) = q11EdgeS001G004082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P08AtanDown ^ 2) 4 1 q11EdgeS001G004082P08AtanH5 q11EdgeS001G004082P08AtanH4 q11EdgeS001G004082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c90cdfe423c1491e : q11EdgeS001G004082P08AtanH3 = N3.frac (144174645814248679139956853288397123642978688548799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanH3_exact : hsum (-q11EdgeS001G004082P08AtanDown ^ 2) 3 3 = q11EdgeS001G004082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge8 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (-5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P08AtanH3 = N3.frac (144174645814248679139956853288397123642978688548799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c90cdfe423c1491e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P08AtanH4 = N3.frac (13248300024986131139433911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2cfc653e54560f15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5542665641643309148225 : Int) * (13248300024986131139433911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-73430897358672823172563592930699328994090457975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH4) = N3.frac (-73430897358672823172563592930699328994090457975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-73430897358672823172563592930699328994090457975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144174645814248679139956853288397123642978688548799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH4)) = N3.frac (144174645814248679139956853288397123642978688548799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144174645814248679139956853288397123642978688548799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144174645814248679139956853288397123642978688548799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH4)) = q11EdgeS001G004082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P08AtanDown ^ 2) 3 2 q11EdgeS001G004082P08AtanH4 q11EdgeS001G004082P08AtanH3 q11EdgeS001G004082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5cea69790d195d3 : q11EdgeS001G004082P08AtanH2 = N3.frac (1220429456612666692947759779713392863618289456675799072987036525265601845893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanH2_exact : hsum (-q11EdgeS001G004082P08AtanDown ^ 2) 2 4 = q11EdgeS001G004082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge8 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (-5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P08AtanH2 = N3.frac (1220429456612666692947759779713392863618289456675799072987036525265601845893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5cea69790d195d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P08AtanH3 = N3.frac (144174645814248679139956853288397123642978688548799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c90cdfe423c1491e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5542665641643309148225 : Int) * (144174645814248679139956853288397123642978688548799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-799111855750729490693077660289933570031376771800972998247314446036731775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH3) = N3.frac (-799111855750729490693077660289933570031376771800972998247314446036731775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-799111855750729490693077660289933570031376771800972998247314446036731775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220429456612666692947759779713392863618289456675799072987036525265601845893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH3)) = N3.frac (1220429456612666692947759779713392863618289456675799072987036525265601845893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220429456612666692947759779713392863618289456675799072987036525265601845893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220429456612666692947759779713392863618289456675799072987036525265601845893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH3)) = q11EdgeS001G004082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P08AtanDown ^ 2) 2 3 q11EdgeS001G004082P08AtanH3 q11EdgeS001G004082P08AtanH2 q11EdgeS001G004082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42e357a3e9acdbd8 : q11EdgeS001G004082P08AtanH1 = N3.frac (492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanH1_exact : hsum (-q11EdgeS001G004082P08AtanDown ^ 2) 1 5 = q11EdgeS001G004082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge8 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (-5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P08AtanH1 = N3.frac (492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42e357a3e9acdbd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P08AtanH2 = N3.frac (1220429456612666692947759779713392863618289456675799072987036525265601845893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5cea69790d195d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5542665641643309148225 : Int) * (1220429456612666692947759779713392863618289456675799072987036525265601845893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1352886483443288271717767868585040482204205661685716995994100985723242964790577215557282708897985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH2) = N3.frac (-1352886483443288271717767868585040482204205661685716995994100985723242964790577215557282708897985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1352886483443288271717767868585040482204205661685716995994100985723242964790577215557282708897985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH2)) = N3.frac (492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH2)) = q11EdgeS001G004082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P08AtanDown ^ 2) 1 4 q11EdgeS001G004082P08AtanH2 q11EdgeS001G004082P08AtanH1 q11EdgeS001G004082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_53048529b5c0c6c6 : q11EdgeS001G004082P08AtanH0 = N3.frac (1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanH0_exact : hsum (-q11EdgeS001G004082P08AtanDown ^ 2) 0 6 = q11EdgeS001G004082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge8 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (-5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P08AtanH0 = N3.frac (1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53048529b5c0c6c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P08AtanH1 = N3.frac (492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42e357a3e9acdbd8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5542665641643309148225 : Int) * (492060118814286940761532246256581497991020539002701072861772510421209513690537389839746959373451071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2727324714174872662383858384661947481216332456328469614389092054026952946037648925717114052353772524510419999163723998975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH1) = N3.frac (-2727324714174872662383858384661947481216332456328469614389092054026952946037648925717114052353772524510419999163723998975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2727324714174872662383858384661947481216332456328469614389092054026952946037648925717114052353772524510419999163723998975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH1)) = N3.frac (1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P08AtanDown ^ 2)) * q11EdgeS001G004082P08AtanH1)) = q11EdgeS001G004082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P08AtanDown ^ 2) 0 5 q11EdgeS001G004082P08AtanH1 q11EdgeS001G004082P08AtanH0 q11EdgeS001G004082P08AtanH1_exact hBridge33
theorem q11EdgeS001G004082P08AtanP0_exact : (q11EdgeS001G004082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9b0ca8c7ab0c55f : q11EdgeS001G004082P08AtanP1 = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanP1_exact : (q11EdgeS001G004082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P08AtanP1 = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9b0ca8c7ab0c55f
  have hBridge2 : q11EdgeS001G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge10 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5542665641643309148225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P08AtanP0 * (q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5542665641643309148225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5542665641643309148225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P08AtanP0 * (q11EdgeS001G004082P08AtanDown ^ 2)) = q11EdgeS001G004082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08AtanDown ^ 2) 0 q11EdgeS001G004082P08AtanP0 q11EdgeS001G004082P08AtanP1 q11EdgeS001G004082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fdf10bb7852dbe39 : q11EdgeS001G004082P08AtanP2 = N3.frac (30721142415053235906229213934639975020650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanP2_exact : (q11EdgeS001G004082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P08AtanP2 = N3.frac (30721142415053235906229213934639975020650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdf10bb7852dbe39
  have hBridge2 : q11EdgeS001G004082P08AtanP1 = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9b0ca8c7ab0c55f
  have hBridge3 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge10 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5542665641643309148225 : Int) * (5542665641643309148225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30721142415053235906229213934639975020650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P08AtanP1 * (q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (30721142415053235906229213934639975020650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30721142415053235906229213934639975020650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30721142415053235906229213934639975020650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P08AtanP1 * (q11EdgeS001G004082P08AtanDown ^ 2)) = q11EdgeS001G004082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08AtanDown ^ 2) 1 q11EdgeS001G004082P08AtanP1 q11EdgeS001G004082P08AtanP2 q11EdgeS001G004082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_193df72ab8afc7c7 : q11EdgeS001G004082P08AtanP3 = N3.frac (170277020535946523802850978554833710839963027805245655354063890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanP3_exact : (q11EdgeS001G004082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P08AtanP3 = N3.frac (170277020535946523802850978554833710839963027805245655354063890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_193df72ab8afc7c7
  have hBridge2 : q11EdgeS001G004082P08AtanP2 = N3.frac (30721142415053235906229213934639975020650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdf10bb7852dbe39
  have hBridge3 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge10 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30721142415053235906229213934639975020650625 : Int) * (5542665641643309148225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (170277020535946523802850978554833710839963027805245655354063890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P08AtanP2 * (q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (170277020535946523802850978554833710839963027805245655354063890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170277020535946523802850978554833710839963027805245655354063890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (170277020535946523802850978554833710839963027805245655354063890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P08AtanP2 * (q11EdgeS001G004082P08AtanDown ^ 2)) = q11EdgeS001G004082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08AtanDown ^ 2) 2 q11EdgeS001G004082P08AtanP2 q11EdgeS001G004082P08AtanP3 q11EdgeS001G004082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9275e336e5c46c6e : q11EdgeS001G004082P08AtanP4 = N3.frac (943788591285982967938721367900866394381910139903435298203382190018674267895198312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanP4_exact : (q11EdgeS001G004082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P08AtanP4 = N3.frac (943788591285982967938721367900866394381910139903435298203382190018674267895198312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9275e336e5c46c6e
  have hBridge2 : q11EdgeS001G004082P08AtanP3 = N3.frac (170277020535946523802850978554833710839963027805245655354063890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_193df72ab8afc7c7
  have hBridge3 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge10 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170277020535946523802850978554833710839963027805245655354063890625 : Int) * (5542665641643309148225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (943788591285982967938721367900866394381910139903435298203382190018674267895198312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P08AtanP3 * (q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (943788591285982967938721367900866394381910139903435298203382190018674267895198312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (943788591285982967938721367900866394381910139903435298203382190018674267895198312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (943788591285982967938721367900866394381910139903435298203382190018674267895198312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P08AtanP3 * (q11EdgeS001G004082P08AtanDown ^ 2)) = q11EdgeS001G004082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08AtanDown ^ 2) 3 q11EdgeS001G004082P08AtanP3 q11EdgeS001G004082P08AtanP4 q11EdgeS001G004082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0df0a0e3c2e54d91 : q11EdgeS001G004082P08AtanP5 = N3.frac (5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanP5_exact : (q11EdgeS001G004082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P08AtanP5 = N3.frac (5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0df0a0e3c2e54d91
  have hBridge2 : q11EdgeS001G004082P08AtanP4 = N3.frac (943788591285982967938721367900866394381910139903435298203382190018674267895198312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9275e336e5c46c6e
  have hBridge3 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge10 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (943788591285982967938721367900866394381910139903435298203382190018674267895198312890625 : Int) * (5542665641643309148225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P08AtanP4 * (q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P08AtanP4 * (q11EdgeS001G004082P08AtanDown ^ 2)) = q11EdgeS001G004082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08AtanDown ^ 2) 4 q11EdgeS001G004082P08AtanP4 q11EdgeS001G004082P08AtanP5 q11EdgeS001G004082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2973ef9a5031070e : q11EdgeS001G004082P08AtanP6 = N3.frac (28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanP6_exact : (q11EdgeS001G004082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P08AtanP6 = N3.frac (28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2973ef9a5031070e
  have hBridge2 : q11EdgeS001G004082P08AtanP5 = N3.frac (5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0df0a0e3c2e54d91
  have hBridge3 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74449080865 : Int) * (74449080865 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5542665641643309148225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P08AtanDown ^ 2) = (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanDown) := pow_two q11EdgeS001G004082P08AtanDown
  have hBridge10 : (q11EdgeS001G004082P08AtanDown ^ 2) = N3.frac (5542665641643309148225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5231104597895757636069813879823168785452081980801627422668245040046455682508593517863420068748750006337890625 : Int) * (5542665641643309148225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P08AtanP5 * (q11EdgeS001G004082P08AtanDown ^ 2)) = N3.frac (28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P08AtanP5 * (q11EdgeS001G004082P08AtanDown ^ 2)) = q11EdgeS001G004082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P08AtanDown ^ 2) 5 q11EdgeS001G004082P08AtanP5 q11EdgeS001G004082P08AtanP6 q11EdgeS001G004082P08AtanP5_exact hBridge19
def q11EdgeS001G004082P08AtanSeries : QI := ⟨((2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Rat) / (9009 * 2 ^ 520)), ((2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G004082P08AtanShifted : QI := ⟨((2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Rat) / (9009 * 2 ^ 520)), ((2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G004082P08AtanPositive : QI := ⟨((4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G004082P08AtanValue : QI := ⟨((413193302759 : Rat) / 274877906944), ((826386605519 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9e73f94f6cc710c4 : q11EdgeS001G004082P08AtanSeries.lo = N3.frac (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec47e6a1d304214f : q11EdgeS001G004082P08AtanSeries.hi = N3.frac (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanSeries_exact : atser q11EdgeS001G004082P08AtanRatio = q11EdgeS001G004082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P08AtanRatio q11EdgeS001G004082P08AtanDown q11EdgeS001G004082P08AtanUp q11EdgeS001G004082P08AtanH0 q11EdgeS001G004082P08AtanP6 q11EdgeS001G004082P08AtanSeries
    q11EdgeS001G004082P08AtanDown_exact q11EdgeS001G004082P08AtanUp_exact q11EdgeS001G004082P08AtanH0_exact q11EdgeS001G004082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P08AtanDown = N3.frac (74449080865) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P08AtanUp = N3.frac (37224540433) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082P08AtanH0 = N3.frac (1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53048529b5c0c6c6
  have hBridge7 : q11EdgeS001G004082P08AtanP6 = N3.frac (28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2973ef9a5031070e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74449080865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74449080865 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (74449080865 : Int) * (1786771840800052779969168127813425281429269781974323424777257842028641849111633298952627115770781744660570478177950288910593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (133023521263028035712192650154362354409763088776107324004905813694145752670635115885950855946210646912500593506901938919054851012102945 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanH0) = N3.frac (133023521263028035712192650154362354409763088776107324004905813694145752670635115885950855946210646912500593506901938919054851012102945) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74449080865 : Int) * (28994263722599154192255740641161892286532280671893988583129032065204669728737452398241712473023027608139687911714207394511962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2158596284504920358439851391754328666396461514174712088732760082951600409410392207950785435720170513405519157555074007083402082454019775390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanP6) = N3.frac (2158596284504920358439851391754328666396461514174712088732760082951600409410392207950785435720170513405519157555074007083402082454019775390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2158596284504920358439851391754328666396461514174712088732760082951600409410392207950785435720170513405519157555074007083402082454019775390625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2158596284504920358439851391754328666396461514174712088732760082951600409410392207950785435720170513405519157555074007083402082454019775390625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanP6) / (13 : Rat)) = N3.frac (2158596284504920358439851391754328666396461514174712088732760082951600409410392207950785435720170513405519157555074007083402082454019775390625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((133023521263028035712192650154362354409763088776107324004905813694145752670635115885950855946210646912500593506901938919054851012102945 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2158596284504920358439851391754328666396461514174712088732760082951600409410392207950785435720170513405519157555074007083402082454019775390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanH0) - ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanP6) / (13 : Rat))) = N3.frac (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((133023521263028035712192650154362354409763088776107324004905813694145752670635115885950855946210646912500593506901938919054851012102945 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2158596284504920358439851391754328666396461514174712088732760082951600409410392207950785435720170513405519157555074007083402082454019775390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2090602403122094350495690778508045447000119656718568270818320762054758868104632203233555102756699344421062481417886220734664846503683375084060437872027456451285 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanH0) + ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanP6) / (13 : Rat))) = N3.frac (2090602403122094350495690778508045447000119656718568270818320762054758868104632203233555102756699344421062481417886220734664846503683375084060437872027456451285) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37224540433 : Int) * 1099511627776 - (74449080865 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G004082P08AtanUp - q11EdgeS001G004082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2090602403122094350495690778508045447000119656718568270818320762054758868104632203233555102756699344421062481417886220734664846503683375084060437872027456451285 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanH0) + ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P08AtanUp - q11EdgeS001G004082P08AtanDown)) = N3.frac (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P08AtanSeries.lo = N3.frac (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e73f94f6cc710c4
  have hBridge52 : q11EdgeS001G004082P08AtanSeries.hi = N3.frac (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec47e6a1d304214f
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanH0) - ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanP6) / (13 : Rat))) = q11EdgeS001G004082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanH0) + ((q11EdgeS001G004082P08AtanDown * q11EdgeS001G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P08AtanUp - q11EdgeS001G004082P08AtanDown)) = q11EdgeS001G004082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c2c339ef3a6f16d : q11EdgeS001G004082P08AtanShifted.lo = N3.frac (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_891763648b60e35f : q11EdgeS001G004082P08AtanShifted.hi = N3.frac (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanShifted_exact : atanS q11EdgeS001G004082P08AtanReduced = q11EdgeS001G004082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P08AtanReduced q11EdgeS001G004082P08AtanRatio q11EdgeS001G004082P08AtanIndex q11EdgeS001G004082P08AtanSeries q11EdgeS001G004082P08AtanShifted
    q11EdgeS001G004082P08AtanIndex_exact q11EdgeS001G004082P08AtanRatio_exact q11EdgeS001G004082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P08AtanSeries.lo = N3.frac (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e73f94f6cc710c4
  have hBridge5 : q11EdgeS001G004082P08AtanSeries.hi = N3.frac (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec47e6a1d304214f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P08AtanSeries.lo) = N3.frac (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P08AtanSeries.hi) = N3.frac (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P08AtanShifted.lo = N3.frac (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2c339ef3a6f16d
  have hBridge17 : q11EdgeS001G004082P08AtanShifted.hi = N3.frac (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_891763648b60e35f
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P08AtanSeries.lo) = q11EdgeS001G004082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P08AtanSeries.hi) = q11EdgeS001G004082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_92ad2c9ea2c5ceaa : q11EdgeS001G004082P08AtanPositive.lo = N3.frac (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08ca7f2339ab225b : q11EdgeS001G004082P08AtanPositive.hi = N3.frac (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P08AtanPositive_exact : atanP q11EdgeS001G004082P08AtanMagnitude = q11EdgeS001G004082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P08AtanMagnitude q11EdgeS001G004082P08AtanReduced q11EdgeS001G004082P08AtanShifted q11EdgeS001G004082P08AtanPositive
    q11EdgeS001G004082P08AtanReduced_exact q11EdgeS001G004082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P08AtanMagnitude = N3.frac (360864874144406794111) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (1 : Int) * 24434537587500000000 < (360864874144406794111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336430336556906794110 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P08AtanShifted.lo = N3.frac (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2c339ef3a6f16d
  have hBridge24 : q11EdgeS001G004082P08AtanShifted.hi = N3.frac (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_891763648b60e35f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2090602403150218183185487552520562256443326291967057391485589487152849013153897177228582371228363182103561480586065101557137598769348465896955146034351824646869 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P08AtanShifted.hi) = N3.frac (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2090602403122091358681240454688428649366090685219036645322662115903803884499157232315387659953099124632448573261554640685112475171109557488774156600618765045035 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P08AtanShifted.lo) = N3.frac (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P08AtanPositive.lo = N3.frac (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92ad2c9ea2c5ceaa
  have hBridge46 : q11EdgeS001G004082P08AtanPositive.hi = N3.frac (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08ca7f2339ab225b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P08AtanShifted.hi) = q11EdgeS001G004082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P08AtanShifted.lo) = q11EdgeS001G004082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P08AtanValue_exact : atanI q11EdgeS001G004082P08AtanArgument = q11EdgeS001G004082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P08AtanArgument q11EdgeS001G004082P08AtanMagnitude q11EdgeS001G004082P08AtanPositive q11EdgeS001G004082P08AtanValue
    q11EdgeS001G004082P08AtanMagnitude_exact q11EdgeS001G004082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P08AtanArgument = N3.frac (360864874144406794111) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (0 : Int) * 24434537587500000000 ≤ (360864874144406794111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360864874144406794111 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P08AtanPositive.lo = N3.frac (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92ad2c9ea2c5ceaa
  have hBridge10 : q11EdgeS001G004082P08AtanPositive.hi = N3.frac (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08ca7f2339ab225b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1652773211036 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2047950251332820215556318921654204878774183287689145560084136917740044120330141710237927818565931395703958861421178613077569315356394501997698212535173003200112748749737951232 rfl
  have hInt13 : (4432899213921944606256597857603513130979838141692725205730618381003692950914274050039564209861979577716963367310427142247339574898763620133423170430960127133705967558489749307 : Int) * 1099511627776 < ((1652773211036 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 901047347320813995138563676217779197457789531591051508761360275777762816850829596256410207610475659473274952309340254894634511065793648604045457970095835199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P08AtanPositive.lo) = N3.frac (1652773211036) 1099511627776 := root129_rdn_cert (1652773211036 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1652773211038 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2048263982028012240520031726340217726980674887885562150235300985691379212342994066468491914554188148041294242450576338879017548901878576600141470894484088505878453218101428223 rfl
  have hInt17 : (4432899213924626989284519486854270850437742525113224189580990526446323978587788106071048919375008463167807488941220529763981313768578830097538510607395280876696718686894999749 : Int) * 1099511627776 ≤ (1652773211038 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 900733616625621970174850871531766349251297931394634918610196207826427724837977240025846111622218907135939571279942529093186277520309574001602199610784749894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G004082P08AtanPositive.hi) = N3.frac (1652773211038) 1099511627776 := root129_rup_cert (1652773211038 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P08AtanValue.lo = N3.frac (413193302759) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G004082P08AtanValue.hi = N3.frac (826386605519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652773211036 : Int) * 274877906944 = (413193302759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P08AtanPositive.lo) = q11EdgeS001G004082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652773211038 : Int) * 549755813888 = (826386605519 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P08AtanPositive.hi) = q11EdgeS001G004082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P08 : EV := ⟨⟨((-238801283881 : Rat) / 274877906944), ((-119400641689 : Rat) / 137438953472)⟩, ⟨((318904784369 : Rat) / 2199023255552), ((19931549241 : Rat) / 137438953472)⟩, ⟨((413193302759 : Rat) / 274877906944), ((826386605519 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G004082P08AtU_exact : edge q11EdgeS001G004082P08U q11EdgeS001G004082Y = q11EdgeS001G004082P08 := by
  refine q11Edge082_exact q11EdgeS001G004082P08U q11EdgeS001G004082Y q11EdgeS001G004082P08LogArgument q11EdgeS001G004082P08AtanArgument q11EdgeS001G004082P08LogValue q11EdgeS001G004082P08AtanValue q11EdgeS001G004082P08
    q11EdgeS001G004082P08LogArgument_exact q11EdgeS001G004082P08AtanArgument_exact q11EdgeS001G004082P08LogValue_exact q11EdgeS001G004082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P08U = N3.frac (360864874144406794111) (312864323564914445000) := rfl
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
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (360864874144406794111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360864874144406794111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P08LogValue.lo = N3.frac (318904784369) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082P08LogValue.hi = N3.frac (19931549241) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318904784369 : Int) * (2199023255552 : Int) = (318904784369 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.lo) = N3.frac (318904784369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (19931549241 : Int) * (137438953472 : Int) = (19931549241 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.hi) = N3.frac (19931549241) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P08AtanValue.lo = N3.frac (413193302759) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G004082P08AtanValue.hi = N3.frac (826386605519) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318904784369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880118471183 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880118471183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (360864874144406794111 : Int) * (-1880118471183 : Int) * (687995923351792473248251248640000 : Int) = (-678468715480027806914411567603313 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.lo) - (1 : Rat))) = N3.frac (-678468715480027806914411567603313) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (413193302759 : Int) * (537496815118587869725196288 : Int) = (63101170544800330961953125 : Int) * 62572864712982889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P08AtanValue.lo) = N3.frac (63101170544800330961953125) (537496815118587869725196288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-678468715480027806914411567603313 : Int) * 537496815118587869725196288 + (63101170544800330961953125 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (-597699217182683383283111567603313 : Int) * 687995923351792473248251248640000 * 537496815118587869725196288 := rfl
  have hBridge57 : ((q11EdgeS001G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P08AtanValue.lo)) = N3.frac (-597699217182683383283111567603313) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((19931549241 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117507404231 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.hi) - (1 : Rat)) = N3.frac (-117507404231) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (360864874144406794111 : Int) * (-117507404231 : Int) * (42999745209487029578015703040000 : Int) = (-42404294638855749423304067283641 : Int) * 312864323564914445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.hi) - (1 : Rat))) = N3.frac (-42404294638855749423304067283641) (42999745209487029578015703040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (826386605519 : Int) * (1074993630237175739450392576 : Int) = (126202341089753377783828125 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P08AtanValue.hi) = N3.frac (126202341089753377783828125) (1074993630237175739450392576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-42404294638855749423304067283641 : Int) * 1074993630237175739450392576 + (126202341089753377783828125 : Int) * 42999745209487029578015703040000) * (42999745209487029578015703040000 : Int) = (-37356200995265614311950942283641 : Int) * 42999745209487029578015703040000 * 1074993630237175739450392576 := rfl
  have hBridge77 : ((q11EdgeS001G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P08AtanValue.hi)) = N3.frac (-37356200995265614311950942283641) (42999745209487029578015703040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-955205135524 : Int) * 687995923351792473248251248640000 ≤ (-597699217182683383283111567603313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235290224178071707439677006938112 rfl
  have hInt80 : (-597699217182683383283111567603313 : Int) * 1099511627776 < ((-955205135524 : Int)+1) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452705699173720765808574241701887 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P08AtanValue.lo))) = N3.frac (-955205135524) 1099511627776 := root129_rdn_cert (-955205135524 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42999745209487029578015703040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-955205133512 : Int)-1) * 42999745209487029578015703040000 < (-37356200995265614311950942283641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21113380696486871390617373507583 rfl
  have hInt84 : (-37356200995265614311950942283641 : Int) * 1099511627776 ≤ (-955205133512 : Int) * 42999745209487029578015703040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21886364513000158187398329532416 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P08AtanValue.hi))) = N3.frac (-955205133512) 1099511627776 := root129_rup_cert (-955205133512 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P08.g.lo = N3.frac (-238801283881) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-955205135524 : Int) * 274877906944 = (-238801283881 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P08AtanValue.lo))) = q11EdgeS001G004082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P08.g.hi = N3.frac (-119400641689) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-955205133512 : Int) * 137438953472 = (-119400641689 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P08AtanValue.hi))) = q11EdgeS001G004082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P08.l.lo = N3.frac (318904784369) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318904784369 : Int) * 2199023255552 = (318904784369 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.lo) = q11EdgeS001G004082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P08.l.hi = N3.frac (19931549241) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (19931549241 : Int) * 137438953472 = (19931549241 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P08LogValue.hi) = q11EdgeS001G004082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P08.a.lo = N3.frac (413193302759) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (413193302759 : Int) * 274877906944 = (413193302759 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G004082P08AtanValue.lo = q11EdgeS001G004082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P08.a.hi = N3.frac (826386605519) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (826386605519 : Int) * 549755813888 = (826386605519 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G004082P08AtanValue.hi = q11EdgeS001G004082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P08_exact : edge (q11EdgeS001G004082X - pinnedEdge 8) q11EdgeS001G004082Y = q11EdgeS001G004082P08 := by
  rw [q11EdgeS001G004082P08U_exact]
  exact q11EdgeS001G004082P08AtU_exact

end Li2Lean.P0.Q11Data
end
