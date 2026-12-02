/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G031.Coordinates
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
def q11EdgeS004G031082F02U : Rat := ((27790678734106353583301 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082F02LogArgument : Rat := ((808684147145785306082489407526548962746056601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082F02AtanArgument : Rat := ((27790678734106353583301 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082F02U_exact : q11EdgeS004G031082X + frequencyEdge 2 = q11EdgeS004G031082F02U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 2 + (5 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (27790678734106353583301 : Int) * 6386789826413462245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G031082X + frequencyEdge 2) = N3.frac (27790678734106353583301) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082F02U = N3.frac (27790678734106353583301) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27790678734106353583301 : Int) * 6386789826413462245000 = (27790678734106353583301 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X + frequencyEdge 2) = q11EdgeS004G031082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082F02LogArgument_exact : q11EdgeS004G031082F02U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082F02LogArgument := by
  have hBridge1 : q11EdgeS004G031082F02U = N3.frac (27790678734106353583301) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27790678734106353583301 : Int) * (27790678734106353583301 : Int) * (40791084286778503195773189768040440025000000 : Int) = (772321824502311119287466907526548962746056601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082F02U * q11EdgeS004G031082F02U) = N3.frac (772321824502311119287466907526548962746056601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02U ^ 2) = (q11EdgeS004G031082F02U * q11EdgeS004G031082F02U) := pow_two q11EdgeS004G031082F02U
  have hBridge8 : (q11EdgeS004G031082F02U ^ 2) = N3.frac (772321824502311119287466907526548962746056601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt10 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206023592530000000 : Int) * (1206023592530000000 : Int) * (1631643371471140127830927590721617601 : Int) = (1454492905738967471800900000000000000 : Int) * 1277357965282692449 * 1277357965282692449 := rfl
  have hBridge14 : (q11EdgeS004G031082Y * q11EdgeS004G031082Y) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G031082Y ^ 2) = (q11EdgeS004G031082Y * q11EdgeS004G031082Y) := pow_two q11EdgeS004G031082Y
  have hBridge16 : (q11EdgeS004G031082Y ^ 2) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := hBridge15.trans hBridge14
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((772321824502311119287466907526548962746056601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (808684147145785306082489407526548962746056601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082F02U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (808684147145785306082489407526548962746056601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082F02LogArgument = N3.frac (808684147145785306082489407526548962746056601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (808684147145785306082489407526548962746056601 : Int) * 40791084286778503195773189768040440025000000 = (808684147145785306082489407526548962746056601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082F02U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082F02AtanArgument_exact : q11EdgeS004G031082F02U / q11EdgeS004G031082Y = q11EdgeS004G031082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G031082F02U = N3.frac (27790678734106353583301) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27790678734106353583301 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (27790678734106353583301 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082F02U / q11EdgeS004G031082Y) = N3.frac (27790678734106353583301) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082F02AtanArgument = N3.frac (27790678734106353583301) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27790678734106353583301 : Int) * 6030117962650000000000 = (27790678734106353583301 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082F02U / q11EdgeS004G031082Y) = q11EdgeS004G031082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082F02LogK : Int := 4
def q11EdgeS004G031082F02LogDown : Rat := ((10643477691 : Rat) / 8589934592)
def q11EdgeS004G031082F02LogUp : Rat := ((1362365144449 : Rat) / 1099511627776)
def q11EdgeS004G031082F02LogY : Rat := ((2053543099 : Rat) / 19233412283)
theorem q11EdgeS004G031082F02LogK_exact : logRed q11EdgeS004G031082F02LogArgument = q11EdgeS004G031082F02LogK := by
  have hBridge1 : q11EdgeS004G031082F02LogArgument = N3.frac (808684147145785306082489407526548962746056601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5138099114168009018183631866487613411503401 : Int) * 808684147145785306082489407526548962746056601 + (-101862928449740957794709149462840601917110546 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082F02LogArgument.num = (808684147145785306082489407526548962746056601 : Int) ∧ q11EdgeS004G031082F02LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (5138099114168009018183631866487613411503401) (-101862928449740957794709149462840601917110546) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 808684147145785306082489407526548962746056601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (808684147145785306082489407526548962746056601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 808684147145785306082489407526548962746056601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 40791084286778503195773189768040440025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40791084286778503195773189768040440025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40791084286778503195773189768040440025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1305314697176912102264742072577294080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (808684147145785306082489407526548962746056601 : Int) * 1 * (1305314697176912102264742072577294080800000000 : Int) = (808684147145785306082489407526548962746056601 : Int) * 40791084286778503195773189768040440025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082F02LogArgument / pow2z (5 : Int)) = N3.frac (808684147145785306082489407526548962746056601) (1305314697176912102264742072577294080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1305314697176912102264742072577294080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305314697176912102264742072577294080799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (808684147145785306082489407526548962746056601 : Int) * 3 ≤ (4 : Int) * 1305314697176912102264742072577294080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2795206347270292490811500067729529434961830197 rfl
  have hBridge42 : (q11EdgeS004G031082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1305314697176912102264742072577294080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305314697176912102264742072577294080799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (808684147145785306082489407526548962746056601 : Int) * 3 < (2 : Int) * 1305314697176912102264742072577294080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184576952916468286282015922574941273361830196 rfl
  have hBridge46 : (q11EdgeS004G031082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G031082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 808684147145785306082489407526548962746056601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G031082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G031082F02LogDown_exact : rdn (q11EdgeS004G031082F02LogArgument / pow2z q11EdgeS004G031082F02LogK) = q11EdgeS004G031082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogArgument = N3.frac (808684147145785306082489407526548962746056601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (652657348588456051132371036288647040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (808684147145785306082489407526548962746056601 : Int) * 1 * (652657348588456051132371036288647040400000000 : Int) = (808684147145785306082489407526548962746056601 : Int) * 40791084286778503195773189768040440025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F02LogArgument / pow2z q11EdgeS004G031082F02LogK) = N3.frac (808684147145785306082489407526548962746056601) (652657348588456051132371036288647040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (652657348588456051132371036288647040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1362365144448 : Int) * 652657348588456051132371036288647040400000000 ≤ (808684147145785306082489407526548962746056601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148089262327981377679600947647384591339749376 rfl
  have hInt18 : (808684147145785306082489407526548962746056601 : Int) * 1099511627776 < ((1362365144448 : Int)+1) * 652657348588456051132371036288647040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504568086260474673452770088641262449060250623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082F02LogArgument / pow2z q11EdgeS004G031082F02LogK)) = N3.frac (1362365144448) 1099511627776 := root129_rdn_cert (1362365144448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F02LogDown = N3.frac (10643477691) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1362365144448 : Int) * 8589934592 = (10643477691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082F02LogArgument / pow2z q11EdgeS004G031082F02LogK)) = q11EdgeS004G031082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F02LogUp_exact : rup (q11EdgeS004G031082F02LogArgument / pow2z q11EdgeS004G031082F02LogK) = q11EdgeS004G031082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogArgument = N3.frac (808684147145785306082489407526548962746056601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (652657348588456051132371036288647040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (808684147145785306082489407526548962746056601 : Int) * 1 * (652657348588456051132371036288647040400000000 : Int) = (808684147145785306082489407526548962746056601 : Int) * 40791084286778503195773189768040440025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F02LogArgument / pow2z q11EdgeS004G031082F02LogK) = N3.frac (808684147145785306082489407526548962746056601) (652657348588456051132371036288647040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (652657348588456051132371036288647040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1362365144449 : Int)-1) * 652657348588456051132371036288647040400000000 < (808684147145785306082489407526548962746056601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148089262327981377679600947647384591339749375 rfl
  have hInt18 : (808684147145785306082489407526548962746056601 : Int) * 1099511627776 ≤ (1362365144449 : Int) * 652657348588456051132371036288647040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504568086260474673452770088641262449060250624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082F02LogArgument / pow2z q11EdgeS004G031082F02LogK)) = N3.frac (1362365144449) 1099511627776 := root129_rup_cert (1362365144449 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F02LogUp = N3.frac (1362365144449) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1362365144449 : Int) * 1099511627776 = (1362365144449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082F02LogArgument / pow2z q11EdgeS004G031082F02LogK)) = q11EdgeS004G031082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F02LogY_exact : logCoordinate q11EdgeS004G031082F02LogDown = q11EdgeS004G031082F02LogY := by
  have hBridge1 : q11EdgeS004G031082F02LogDown = N3.frac (10643477691) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((10643477691 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (2053543099 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082F02LogDown - (1 : Rat)) = N3.frac (2053543099) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((10643477691 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (19233412283 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082F02LogDown + (1 : Rat)) = N3.frac (19233412283) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2053543099 : Int) * 8589934592 * (19233412283 : Int) = (2053543099 : Int) * 8589934592 * (19233412283 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082F02LogDown - (1 : Rat)) / (q11EdgeS004G031082F02LogDown + (1 : Rat))) = N3.frac (2053543099) (19233412283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082F02LogDown = ((q11EdgeS004G031082F02LogDown - (1 : Rat)) / (q11EdgeS004G031082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082F02LogDown = N3.frac (2053543099) (19233412283) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt23 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2053543099 : Int) * 19233412283 = (2053543099 : Int) * 19233412283 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082F02LogDown = q11EdgeS004G031082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082F02LogH0 : Rat := ((24094900733459693563650174964291663050659044701670833756205444621668497022641676460526710896295424989880332 : Rat) / 24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785)
def q11EdgeS004G031082F02LogH1 : Rat := ((21777967482128336121253771827102553575013028883257289479283873158058303272674904450947 : Rat) / 64886443116147592253025161011886801621444982135413338392935676777619983209553394345065)
def q11EdgeS004G031082F02LogH2 : Rat := ((35369153783636629401832336745783622898591665591056775182603792992 : Rat) / 175404724072659218388825175884747866290759401002680301020839957585)
def q11EdgeS004G031082F02LogH3 : Rat := ((13668782829512432769615066459756188634439295 : Rat) / 94832805589089561039783524225623570139777253)
def q11EdgeS004G031082F02LogH4 : Rat := ((4107118981861462707188 : Rat) / 36622490656737671936811)
def q11EdgeS004G031082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F02LogP1 : Rat := ((4217039259450523801 : Rat) / 369924148047855272089)
def q11EdgeS004G031082F02LogP2 : Rat := ((17783420115747022193064778613267487601 : Rat) / 136843875308931545511953137410712222423921)
def q11EdgeS004G031082F02LogP3 : Rat := ((74993380795407370725824657335143473381785505202722891401 : Rat) / 50621853989223439650454596214934449145962309091682626557240969)
def q11EdgeS004G031082F02LogP4 : Rat := ((316250031013155832214557237135337001130762339465335516706646504442688735201 : Rat) / 18726246209566404690627752095782626730575752420032709492910729228750355904633014241)
def q11EdgeS004G031082F02LogP5 : Rat := ((1333638796584923855972019626836909403970022555289377290762553960196913697004555771701637019001 : Rat) / 6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449)
def q11EdgeS004G031082F02LogP6 : Rat := ((5624007163124975047958174086777867778697041606540021192473451009213736429518558658364299324278455707981639742801 : Rat) / 2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961)
theorem q11EdgeS004G031082F02LogH6_exact : hsum (q11EdgeS004G031082F02LogY ^ 2) 6 0 = q11EdgeS004G031082F02LogH6 := by
  have hBridge1 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt2 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge6 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge8 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082F02LogH5_exact : hsum (q11EdgeS004G031082F02LogY ^ 2) 5 1 = q11EdgeS004G031082F02LogH5 := by
  have hBridge1 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt2 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge6 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge8 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4217039259450523801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 369924148047855272089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH6)) = q11EdgeS004G031082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 5 0 q11EdgeS004G031082F02LogH6 q11EdgeS004G031082F02LogH5 q11EdgeS004G031082F02LogH6_exact hBridge32
theorem q11EdgeS004G031082F02LogH4_exact : hsum (q11EdgeS004G031082F02LogY ^ 2) 4 2 = q11EdgeS004G031082F02LogH4 := by
  have hBridge1 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt2 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge6 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge8 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogH4 = N3.frac (4107118981861462707188) (36622490656737671936811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4069165628526407992979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4217039259450523801 : Int) * (1 : Int) * (4069165628526407992979 : Int) = (4217039259450523801 : Int) * 369924148047855272089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH5) = N3.frac (4217039259450523801) (4069165628526407992979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4069165628526407992979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36622490656737671936811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4069165628526407992979 + (4217039259450523801 : Int) * 9) * (36622490656737671936811 : Int) = (4107118981861462707188 : Int) * 9 * 4069165628526407992979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH5)) = N3.frac (4107118981861462707188) (36622490656737671936811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36622490656737671936811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36622490656737671936811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4107118981861462707188 : Int) * 36622490656737671936811 = (4107118981861462707188 : Int) * 36622490656737671936811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH5)) = q11EdgeS004G031082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 4 1 q11EdgeS004G031082F02LogH5 q11EdgeS004G031082F02LogH4 q11EdgeS004G031082F02LogH5_exact hBridge32
theorem q11EdgeS004G031082F02LogH3_exact : hsum (q11EdgeS004G031082F02LogY ^ 2) 3 3 = q11EdgeS004G031082F02LogH3 := by
  have hBridge1 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt2 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge6 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge8 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogH3 = N3.frac (13668782829512432769615066459756188634439295) (94832805589089561039783524225623570139777253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F02LogH4 = N3.frac (4107118981861462707188) (36622490656737671936811) := rfl
  have hInt19 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36622490656737671936811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13547543655584223005683360603660510019968179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4217039259450523801 : Int) * (4107118981861462707188 : Int) * (13547543655584223005683360603660510019968179 : Int) = (17319881989744251990243693727954087781588 : Int) * 369924148047855272089 * 36622490656737671936811 := rfl
  have hBridge23 : ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH4) = N3.frac (17319881989744251990243693727954087781588) (13547543655584223005683360603660510019968179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13547543655584223005683360603660510019968179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94832805589089561039783524225623570139777253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13547543655584223005683360603660510019968179 + (17319881989744251990243693727954087781588 : Int) * 7) * (94832805589089561039783524225623570139777253 : Int) = (13668782829512432769615066459756188634439295 : Int) * 7 * 13547543655584223005683360603660510019968179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH4)) = N3.frac (13668782829512432769615066459756188634439295) (94832805589089561039783524225623570139777253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94832805589089561039783524225623570139777253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94832805589089561039783524225623570139777253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13668782829512432769615066459756188634439295 : Int) * 94832805589089561039783524225623570139777253 = (13668782829512432769615066459756188634439295 : Int) * 94832805589089561039783524225623570139777253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH4)) = q11EdgeS004G031082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 3 2 q11EdgeS004G031082F02LogH4 q11EdgeS004G031082F02LogH3 q11EdgeS004G031082F02LogH4_exact hBridge32
theorem q11EdgeS004G031082F02LogH2_exact : hsum (q11EdgeS004G031082F02LogY ^ 2) 2 4 = q11EdgeS004G031082F02LogH2 := by
  have hBridge1 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt2 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge6 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge8 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogH2 = N3.frac (35369153783636629401832336745783622898591665591056775182603792992) (175404724072659218388825175884747866290759401002680301020839957585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F02LogH3 = N3.frac (13668782829512432769615066459756188634439295) (94832805589089561039783524225623570139777253) := rfl
  have hInt19 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94832805589089561039783524225623570139777253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35080944814531843677765035176949573258151880200536060204167991517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4217039259450523801 : Int) * (13668782829512432769615066459756188634439295 : Int) * (35080944814531843677765035176949573258151880200536060204167991517 : Int) = (57641793820957144813460313766809928087957078104142995687160295 : Int) * 369924148047855272089 * 94832805589089561039783524225623570139777253 := rfl
  have hBridge23 : ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH3) = N3.frac (57641793820957144813460313766809928087957078104142995687160295) (35080944814531843677765035176949573258151880200536060204167991517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35080944814531843677765035176949573258151880200536060204167991517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175404724072659218388825175884747866290759401002680301020839957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35080944814531843677765035176949573258151880200536060204167991517 + (57641793820957144813460313766809928087957078104142995687160295 : Int) * 5) * (175404724072659218388825175884747866290759401002680301020839957585 : Int) = (35369153783636629401832336745783622898591665591056775182603792992 : Int) * 5 * 35080944814531843677765035176949573258151880200536060204167991517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH3)) = N3.frac (35369153783636629401832336745783622898591665591056775182603792992) (175404724072659218388825175884747866290759401002680301020839957585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175404724072659218388825175884747866290759401002680301020839957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175404724072659218388825175884747866290759401002680301020839957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35369153783636629401832336745783622898591665591056775182603792992 : Int) * 175404724072659218388825175884747866290759401002680301020839957585 = (35369153783636629401832336745783622898591665591056775182603792992 : Int) * 175404724072659218388825175884747866290759401002680301020839957585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH3)) = q11EdgeS004G031082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 2 3 q11EdgeS004G031082F02LogH3 q11EdgeS004G031082F02LogH2 q11EdgeS004G031082F02LogH3_exact hBridge32
theorem q11EdgeS004G031082F02LogH1_exact : hsum (q11EdgeS004G031082F02LogY ^ 2) 1 5 = q11EdgeS004G031082F02LogH1 := by
  have hBridge1 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt2 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge6 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge8 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogH1 = N3.frac (21777967482128336121253771827102553575013028883257289479283873158058303272674904450947) (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F02LogH2 = N3.frac (35369153783636629401832336745783622898591665591056775182603792992) (175404724072659218388825175884747866290759401002680301020839957585) := rfl
  have hInt19 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175404724072659218388825175884747866290759401002680301020839957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4217039259450523801 : Int) * (35369153783636629401832336745783622898591665591056775182603792992 : Int) * (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 : Int) = (149153110079138703578718156473619701198034838119510014971980898851642202823773002592 : Int) * 369924148047855272089 * 175404724072659218388825175884747866290759401002680301020839957585 := rfl
  have hBridge23 : ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH2) = N3.frac (149153110079138703578718156473619701198034838119510014971980898851642202823773002592) (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 + (149153110079138703578718156473619701198034838119510014971980898851642202823773002592 : Int) * 3) * (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 : Int) = (21777967482128336121253771827102553575013028883257289479283873158058303272674904450947 : Int) * 3 * 64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH2)) = N3.frac (21777967482128336121253771827102553575013028883257289479283873158058303272674904450947) (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21777967482128336121253771827102553575013028883257289479283873158058303272674904450947 : Int) * 64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 = (21777967482128336121253771827102553575013028883257289479283873158058303272674904450947 : Int) * 64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH2)) = q11EdgeS004G031082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 1 4 q11EdgeS004G031082F02LogH2 q11EdgeS004G031082F02LogH1 q11EdgeS004G031082F02LogH2_exact hBridge32
theorem q11EdgeS004G031082F02LogH0_exact : hsum (q11EdgeS004G031082F02LogY ^ 2) 0 6 = q11EdgeS004G031082F02LogH0 := by
  have hBridge1 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt2 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge6 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge8 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F02LogH0 = N3.frac (24094900733459693563650174964291663050659044701670833756205444621668497022641676460526710896295424989880332) (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F02LogH1 = N3.frac (21777967482128336121253771827102553575013028883257289479283873158058303272674904450947) (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065) := rfl
  have hInt19 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4217039259450523801 : Int) * (21777967482128336121253771827102553575013028883257289479283873158058303272674904450947 : Int) * (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 : Int) = (91838543863172066987777797655872474814113701490617925929075619630272458404968554583733576118825460489547 : Int) * 369924148047855272089 * 64886443116147592253025161011886801621444982135413338392935676777619983209553394345065 := rfl
  have hBridge23 : ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH1) = N3.frac (91838543863172066987777797655872474814113701490617925929075619630272458404968554583733576118825460489547) (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 + (91838543863172066987777797655872474814113701490617925929075619630272458404968554583733576118825460489547 : Int) * 1) * (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 : Int) = (24094900733459693563650174964291663050659044701670833756205444621668497022641676460526710896295424989880332 : Int) * 1 * 24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH1)) = N3.frac (24094900733459693563650174964291663050659044701670833756205444621668497022641676460526710896295424989880332) (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24094900733459693563650174964291663050659044701670833756205444621668497022641676460526710896295424989880332 : Int) * 24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 = (24094900733459693563650174964291663050659044701670833756205444621668497022641676460526710896295424989880332 : Int) * 24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F02LogY ^ 2) * q11EdgeS004G031082F02LogH1)) = q11EdgeS004G031082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 0 5 q11EdgeS004G031082F02LogH1 q11EdgeS004G031082F02LogH0 q11EdgeS004G031082F02LogH1_exact hBridge32
theorem q11EdgeS004G031082F02LogP0_exact : (q11EdgeS004G031082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F02LogP0 := by
  have hBridge1 : q11EdgeS004G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082F02LogP1_exact : (q11EdgeS004G031082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F02LogP1 := by
  have hBridge1 : q11EdgeS004G031082F02LogP1 = N3.frac (4217039259450523801) (369924148047855272089) := rfl
  have hBridge2 : q11EdgeS004G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt4 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge8 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge10 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4217039259450523801 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 1 * 369924148047855272089 := rfl
  have hBridge15 : (q11EdgeS004G031082F02LogP0 * (q11EdgeS004G031082F02LogY ^ 2)) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4217039259450523801 : Int) * 369924148047855272089 = (4217039259450523801 : Int) * 369924148047855272089 := rfl
  have hBridge19 : (q11EdgeS004G031082F02LogP0 * (q11EdgeS004G031082F02LogY ^ 2)) = q11EdgeS004G031082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 0 q11EdgeS004G031082F02LogP0 q11EdgeS004G031082F02LogP1 q11EdgeS004G031082F02LogP0_exact hBridge19
theorem q11EdgeS004G031082F02LogP2_exact : (q11EdgeS004G031082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F02LogP2 := by
  have hBridge1 : q11EdgeS004G031082F02LogP2 = N3.frac (17783420115747022193064778613267487601) (136843875308931545511953137410712222423921) := rfl
  have hBridge2 : q11EdgeS004G031082F02LogP1 = N3.frac (4217039259450523801) (369924148047855272089) := rfl
  have hBridge3 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt4 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge8 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge10 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge9.trans hBridge8
  have hInt11 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136843875308931545511953137410712222423921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4217039259450523801 : Int) * (4217039259450523801 : Int) * (136843875308931545511953137410712222423921 : Int) = (17783420115747022193064778613267487601 : Int) * 369924148047855272089 * 369924148047855272089 := rfl
  have hBridge15 : (q11EdgeS004G031082F02LogP1 * (q11EdgeS004G031082F02LogY ^ 2)) = N3.frac (17783420115747022193064778613267487601) (136843875308931545511953137410712222423921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136843875308931545511953137410712222423921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136843875308931545511953137410712222423921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17783420115747022193064778613267487601 : Int) * 136843875308931545511953137410712222423921 = (17783420115747022193064778613267487601 : Int) * 136843875308931545511953137410712222423921 := rfl
  have hBridge19 : (q11EdgeS004G031082F02LogP1 * (q11EdgeS004G031082F02LogY ^ 2)) = q11EdgeS004G031082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 1 q11EdgeS004G031082F02LogP1 q11EdgeS004G031082F02LogP2 q11EdgeS004G031082F02LogP1_exact hBridge19
theorem q11EdgeS004G031082F02LogP3_exact : (q11EdgeS004G031082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F02LogP3 := by
  have hBridge1 : q11EdgeS004G031082F02LogP3 = N3.frac (74993380795407370725824657335143473381785505202722891401) (50621853989223439650454596214934449145962309091682626557240969) := rfl
  have hBridge2 : q11EdgeS004G031082F02LogP2 = N3.frac (17783420115747022193064778613267487601) (136843875308931545511953137410712222423921) := rfl
  have hBridge3 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt4 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge8 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge10 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge9.trans hBridge8
  have hInt11 : (136843875308931545511953137410712222423921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50621853989223439650454596214934449145962309091682626557240969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17783420115747022193064778613267487601 : Int) * (4217039259450523801 : Int) * (50621853989223439650454596214934449145962309091682626557240969 : Int) = (74993380795407370725824657335143473381785505202722891401 : Int) * 136843875308931545511953137410712222423921 * 369924148047855272089 := rfl
  have hBridge15 : (q11EdgeS004G031082F02LogP2 * (q11EdgeS004G031082F02LogY ^ 2)) = N3.frac (74993380795407370725824657335143473381785505202722891401) (50621853989223439650454596214934449145962309091682626557240969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50621853989223439650454596214934449145962309091682626557240969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50621853989223439650454596214934449145962309091682626557240969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74993380795407370725824657335143473381785505202722891401 : Int) * 50621853989223439650454596214934449145962309091682626557240969 = (74993380795407370725824657335143473381785505202722891401 : Int) * 50621853989223439650454596214934449145962309091682626557240969 := rfl
  have hBridge19 : (q11EdgeS004G031082F02LogP2 * (q11EdgeS004G031082F02LogY ^ 2)) = q11EdgeS004G031082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 2 q11EdgeS004G031082F02LogP2 q11EdgeS004G031082F02LogP3 q11EdgeS004G031082F02LogP2_exact hBridge19
theorem q11EdgeS004G031082F02LogP4_exact : (q11EdgeS004G031082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F02LogP4 := by
  have hBridge1 : q11EdgeS004G031082F02LogP4 = N3.frac (316250031013155832214557237135337001130762339465335516706646504442688735201) (18726246209566404690627752095782626730575752420032709492910729228750355904633014241) := rfl
  have hBridge2 : q11EdgeS004G031082F02LogP3 = N3.frac (74993380795407370725824657335143473381785505202722891401) (50621853989223439650454596214934449145962309091682626557240969) := rfl
  have hBridge3 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt4 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge8 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge10 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge9.trans hBridge8
  have hInt11 : (50621853989223439650454596214934449145962309091682626557240969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18726246209566404690627752095782626730575752420032709492910729228750355904633014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74993380795407370725824657335143473381785505202722891401 : Int) * (4217039259450523801 : Int) * (18726246209566404690627752095782626730575752420032709492910729228750355904633014241 : Int) = (316250031013155832214557237135337001130762339465335516706646504442688735201 : Int) * 50621853989223439650454596214934449145962309091682626557240969 * 369924148047855272089 := rfl
  have hBridge15 : (q11EdgeS004G031082F02LogP3 * (q11EdgeS004G031082F02LogY ^ 2)) = N3.frac (316250031013155832214557237135337001130762339465335516706646504442688735201) (18726246209566404690627752095782626730575752420032709492910729228750355904633014241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18726246209566404690627752095782626730575752420032709492910729228750355904633014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18726246209566404690627752095782626730575752420032709492910729228750355904633014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316250031013155832214557237135337001130762339465335516706646504442688735201 : Int) * 18726246209566404690627752095782626730575752420032709492910729228750355904633014241 = (316250031013155832214557237135337001130762339465335516706646504442688735201 : Int) * 18726246209566404690627752095782626730575752420032709492910729228750355904633014241 := rfl
  have hBridge19 : (q11EdgeS004G031082F02LogP3 * (q11EdgeS004G031082F02LogY ^ 2)) = q11EdgeS004G031082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 3 q11EdgeS004G031082F02LogP3 q11EdgeS004G031082F02LogP4 q11EdgeS004G031082F02LogP3_exact hBridge19
theorem q11EdgeS004G031082F02LogP5_exact : (q11EdgeS004G031082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F02LogP5 := by
  have hBridge1 : q11EdgeS004G031082F02LogP5 = N3.frac (1333638796584923855972019626836909403970022555289377290762553960196913697004555771701637019001) (6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449) := rfl
  have hBridge2 : q11EdgeS004G031082F02LogP4 = N3.frac (316250031013155832214557237135337001130762339465335516706646504442688735201) (18726246209566404690627752095782626730575752420032709492910729228750355904633014241) := rfl
  have hBridge3 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt4 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge8 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge10 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge9.trans hBridge8
  have hInt11 : (18726246209566404690627752095782626730575752420032709492910729228750355904633014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316250031013155832214557237135337001130762339465335516706646504442688735201 : Int) * (4217039259450523801 : Int) * (6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449 : Int) = (1333638796584923855972019626836909403970022555289377290762553960196913697004555771701637019001 : Int) * 18726246209566404690627752095782626730575752420032709492910729228750355904633014241 * 369924148047855272089 := rfl
  have hBridge15 : (q11EdgeS004G031082F02LogP4 * (q11EdgeS004G031082F02LogY ^ 2)) = N3.frac (1333638796584923855972019626836909403970022555289377290762553960196913697004555771701637019001) (6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1333638796584923855972019626836909403970022555289377290762553960196913697004555771701637019001 : Int) * 6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449 = (1333638796584923855972019626836909403970022555289377290762553960196913697004555771701637019001 : Int) * 6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449 := rfl
  have hBridge19 : (q11EdgeS004G031082F02LogP4 * (q11EdgeS004G031082F02LogY ^ 2)) = q11EdgeS004G031082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 4 q11EdgeS004G031082F02LogP4 q11EdgeS004G031082F02LogP5 q11EdgeS004G031082F02LogP4_exact hBridge19
theorem q11EdgeS004G031082F02LogP6_exact : (q11EdgeS004G031082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F02LogP6 := by
  have hBridge1 : q11EdgeS004G031082F02LogP6 = N3.frac (5624007163124975047958174086777867778697041606540021192473451009213736429518558658364299324278455707981639742801) (2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961) := rfl
  have hBridge2 : q11EdgeS004G031082F02LogP5 = N3.frac (1333638796584923855972019626836909403970022555289377290762553960196913697004555771701637019001) (6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449) := rfl
  have hBridge3 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hInt4 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge8 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge10 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge9.trans hBridge8
  have hInt11 : (6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1333638796584923855972019626836909403970022555289377290762553960196913697004555771701637019001 : Int) * (4217039259450523801 : Int) * (2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961 : Int) = (5624007163124975047958174086777867778697041606540021192473451009213736429518558658364299324278455707981639742801 : Int) * 6927290675208231312168079990371079531268378355030365318983079077067308676547390449045592300195266819449 * 369924148047855272089 := rfl
  have hBridge15 : (q11EdgeS004G031082F02LogP5 * (q11EdgeS004G031082F02LogY ^ 2)) = N3.frac (5624007163124975047958174086777867778697041606540021192473451009213736429518558658364299324278455707981639742801) (2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5624007163124975047958174086777867778697041606540021192473451009213736429518558658364299324278455707981639742801 : Int) * 2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961 = (5624007163124975047958174086777867778697041606540021192473451009213736429518558658364299324278455707981639742801 : Int) * 2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961 := rfl
  have hBridge19 : (q11EdgeS004G031082F02LogP5 * (q11EdgeS004G031082F02LogY ^ 2)) = q11EdgeS004G031082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02LogY ^ 2) 5 q11EdgeS004G031082F02LogP5 q11EdgeS004G031082F02LogP6 q11EdgeS004G031082F02LogP5_exact hBridge19
def q11EdgeS004G031082F02LogPositive : QI := ⟨((3284180629147 : Rat) / 1099511627776), ((1642090314575 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082F02LogPositive_exact : logPos q11EdgeS004G031082F02LogArgument q11EdgeS004G031082F02LogK = q11EdgeS004G031082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082F02LogArgument q11EdgeS004G031082F02LogK q11EdgeS004G031082F02LogDown q11EdgeS004G031082F02LogUp q11EdgeS004G031082F02LogY q11EdgeS004G031082F02LogH0 q11EdgeS004G031082F02LogP6 q11EdgeS004G031082F02LogPositive
    q11EdgeS004G031082F02LogDown_exact q11EdgeS004G031082F02LogUp_exact q11EdgeS004G031082F02LogY_exact q11EdgeS004G031082F02LogH0_exact q11EdgeS004G031082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F02LogDown = N3.frac (10643477691) (8589934592) := rfl
  have hBridge5 : q11EdgeS004G031082F02LogUp = N3.frac (1362365144449) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082F02LogY = N3.frac (2053543099) (19233412283) := rfl
  have hBridge7 : q11EdgeS004G031082F02LogH0 = N3.frac (24094900733459693563650174964291663050659044701670833756205444621668497022641676460526710896295424989880332) (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785) := rfl
  have hBridge8 : q11EdgeS004G031082F02LogP6 = N3.frac (5624007163124975047958174086777867778697041606540021192473451009213736429518558658364299324278455707981639742801) (2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (10643477691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10643477690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (19233412283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19233412282 rfl
  have hInt15 : (0 : Int) * 19233412283 ≤ (2053543099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2053543099 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G031082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2053543099 : Int) * (24094900733459693563650174964291663050659044701670833756205444621668497022641676460526710896295424989880332 : Int) * (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 : Int) = (49479917122286192112288534048063716080914168649048654429631939229054007926547861445305373066255574653240900614428868 : Int) * 19233412283 * 24003062189596521496662397166635790575844931000180215830276369002038224564236707905942977320176599529390785 := rfl
  have hBridge21 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0) = N3.frac (49479917122286192112288534048063716080914168649048654429631939229054007926547861445305373066255574653240900614428868) (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (49479917122286192112288534048063716080914168649048654429631939229054007926547861445305373066255574653240900614428868 : Int) * (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 : Int) = (98959834244572384224577068096127432161828337298097308859263878458108015853095722890610746132511149306481801228857736 : Int) * 1 * 461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) = N3.frac (98959834244572384224577068096127432161828337298097308859263878458108015853095722890610746132511149306481801228857736) (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49287005729336885091095460718390121101436334741204238360439147688701496186342926028195702084986418842763613018858276139781210777617963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2053543099 : Int) * (5624007163124975047958174086777867778697041606540021192473451009213736429518558658364299324278455707981639742801 : Int) * (49287005729336885091095460718390121101436334741204238360439147688701496186342926028195702084986418842763613018858276139781210777617963 : Int) = (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299 : Int) * 19233412283 * 2562572101306257070842381459410122763884618733371756234215340128197755026844860050369654007847091021709349015926685532058961 := rfl
  have hBridge31 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) = N3.frac (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299) (49287005729336885091095460718390121101436334741204238360439147688701496186342926028195702084986418842763613018858276139781210777617963) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (19233412283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2053543099 : Int) * (2053543099 : Int) * (369924148047855272089 : Int) = (4217039259450523801 : Int) * 19233412283 * 19233412283 := rfl
  have hBridge36 : (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) = N3.frac (4217039259450523801) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G031082F02LogY ^ 2) = (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogY) := pow_two q11EdgeS004G031082F02LogY
  have hBridge38 : (q11EdgeS004G031082F02LogY ^ 2) = N3.frac (4217039259450523801) (369924148047855272089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 369924148047855272089 - (4217039259450523801 : Int) * 1) * (369924148047855272089 : Int) = (365707108788404748288 : Int) * 1 * 369924148047855272089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2)) = N3.frac (365707108788404748288) (369924148047855272089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49287005729336885091095460718390121101436334741204238360439147688701496186342926028195702084986418842763613018858276139781210777617963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (369924148047855272089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48725146658394350615321299473784244285568548964049664928334939851847517842757451834930286925864835274816503497554550931722619423031296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (365707108788404748288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299 : Int) * 369924148047855272089 * (48725146658394350615321299473784244285568548964049664928334939851847517842757451834930286925864835274816503497554550931722619423031296 : Int) = (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299 : Int) * 49287005729336885091095460718390121101436334741204238360439147688701496186342926028195702084986418842763613018858276139781210777617963 * (365707108788404748288 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))) = N3.frac (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299) (48725146658394350615321299473784244285568548964049664928334939851847517842757451834930286925864835274816503497554550931722619423031296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48725146658394350615321299473784244285568548964049664928334939851847517842757451834930286925864835274816503497554550931722619423031296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299 : Int) * (24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648 : Int) = (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299 : Int) * 1 * 48725146658394350615321299473784244285568548964049664928334939851847517842757451834930286925864835274816503497554550931722619423031296 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2)))) = N3.frac (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299) (24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G031082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G031082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G031082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G031082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1362365144449 : Int) * 8589934592 - (10643477691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge70 : (q11EdgeS004G031082F02LogUp - q11EdgeS004G031082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1362365144448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10643477691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 8589934592 * (1362365144448 : Int) = (1 : Int) * 1099511627776 * (10643477691 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G031082F02LogUp - q11EdgeS004G031082F02LogDown) / q11EdgeS004G031082F02LogDown) = N3.frac (1) (1362365144448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((98959834244572384224577068096127432161828337298097308859263878458108015853095722890610746132511149306481801228857736 : Int) * 24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648 - (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299 : Int) * 461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155) * (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) = (78334014865113201281030652863684983664648414667576241852135406288206898554087695371459011152226837802311611710526849030251224788902779 : Int) * 461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 * 24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) = N3.frac (78334014865113201281030652863684983664648414667576241852135406288206898554087695371459011152226837802311611710526849030251224788902779) (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G031082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((78334014865113201281030652863684983664648414667576241852135406288206898554087695371459011152226837802311611710526849030251224788902779 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720) * (34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 : Int) = (104097838947695707764622421861684994750537508525155114967908717063053996354479151325176155007898773612905348974469658244136408078815565913559741176971 : Int) * 365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) + ((q11EdgeS004G031082F02LogK : Rat) * L2.lo)) = N3.frac (104097838947695707764622421861684994750537508525155114967908717063053996354479151325176155007898773612905348974469658244136408078815565913559741176971) (34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((98959834244572384224577068096127432161828337298097308859263878458108015853095722890610746132511149306481801228857736 : Int) * 24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648 + (11549141098561859784281702436543317522877769002826133787117606060685453860842736025310705505342385873502855512533128480299 : Int) * 461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155) * (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) = (78334014865459675513987508657213434737744714193262574922220190301820426735908258987284293232986158967471883286731934695627218643311749 : Int) * 461660791146998611367980093168997212248871539002153638363628558848442440369302620357646868687475033117756743726012155 * 24362573329197175307660649736892122142784274482024832464167469925923758921378725917465143462932417637408251748777275465861309711515648 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) = N3.frac (78334014865459675513987508657213434737744714193262574922220190301820426735908258987284293232986158967471883286731934695627218643311749) (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1362365144448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((78334014865459675513987508657213434737744714193262574922220190301820426735908258987284293232986158967471883286731934695627218643311749 : Int) * 1362365144448 + (1 : Int) * 365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720) * (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) = (78334014865727913879764273452178652313737662790086719114985265836227785450213679942631233833197630439946113767259164421166541612768389 : Int) * 365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 * 1362365144448 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) + ((q11EdgeS004G031082F02LogUp - q11EdgeS004G031082F02LogDown) / q11EdgeS004G031082F02LogDown)) = N3.frac (78334014865727913879764273452178652313737662790086719114985265836227785450213679942631233833197630439946113767259164421166541612768389) (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G031082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((78334014865727913879764273452178652313737662790086719114985265836227785450213679942631233833197630439946113767259164421166541612768389 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720) * (34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 : Int) = (104097838947754331326500185131895785305304057359643411914569418434909005132476743561382939086139503535455780289367983253402289801150641914531695387509 : Int) * 365438599937957629614909746053381832141764117230372486962512048888856383820680888761977151943986264561123776231659131987919645672734720 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) + ((q11EdgeS004G031082F02LogUp - q11EdgeS004G031082F02LogDown) / q11EdgeS004G031082F02LogDown)) + ((q11EdgeS004G031082F02LogK : Rat) * L2.hi)) = N3.frac (104097838947754331326500185131895785305304057359643411914569418434909005132476743561382939086139503535455780289367983253402289801150641914531695387509) (34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3284180629147 : Int) * 34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 ≤ (104097838947695707764622421861684994750537508525155114967908717063053996354479151325176155007898773612905348974469658244136408078815565913559741176971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13846573242963902964998281045719112551537197292941749493770804040367132638414624280286638688267044265316289333319301297301184120691532112638295146496 rfl
  have hInt114 : (104097838947695707764622421861684994750537508525155114967908717063053996354479151325176155007898773612905348974469658244136408078815565913559741176971 : Int) * 1099511627776 < ((3284180629147 : Int)+1) * 34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21004367455464978643479287204305857707343810591119347361632337829068786533937297636863587136469194649280628413382810136483266951308467887361704853503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) + ((q11EdgeS004G031082F02LogK : Rat) * L2.lo))) = N3.frac (3284180629147) 1099511627776 := root129_rdn_cert (3284180629147 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3284180629150 : Int)-1) * 34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 < (104097838947754331326500185131895785305304057359643411914569418434909005132476743561382939086139503535455780289367983253402289801150641914531695387509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8601979792352692115494398056843356715798165369777968721101494456396547734131826046610886564609710930863824713734973734258151506037464265011687849983 rfl
  have hInt118 : (104097838947754331326500185131895785305304057359643411914569418434909005132476743561382939086139503535455780289367983253402289801150641914531695387509 : Int) * 1099511627776 ≤ (3284180629150 : Int) * 34850940698428881608477568250024970258881007884061096855403141869435919172351921917150225824736238914596917746702111433784451072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26248960906076189492983170193181613543082842514283128134301647413039371438220095870539339260126527983733093032967137699526299565962535734988312150016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) + ((q11EdgeS004G031082F02LogUp - q11EdgeS004G031082F02LogDown) / q11EdgeS004G031082F02LogDown)) + ((q11EdgeS004G031082F02LogK : Rat) * L2.hi))) = N3.frac (3284180629150) 1099511627776 := root129_rup_cert (3284180629150 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G031082F02LogPositive.lo = N3.frac (3284180629147) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G031082F02LogPositive.hi = N3.frac (1642090314575) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3284180629147 : Int) * 1099511627776 = (3284180629147 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) + ((q11EdgeS004G031082F02LogK : Rat) * L2.lo))) = q11EdgeS004G031082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3284180629150 : Int) * 549755813888 = (1642090314575 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F02LogY * q11EdgeS004G031082F02LogP6) / ((1 : Rat) - (q11EdgeS004G031082F02LogY ^ 2))))) + ((q11EdgeS004G031082F02LogUp - q11EdgeS004G031082F02LogDown) / q11EdgeS004G031082F02LogDown)) + ((q11EdgeS004G031082F02LogK : Rat) * L2.hi))) = q11EdgeS004G031082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G031082F02LogValue : QI := ⟨((3284180629147 : Rat) / 1099511627776), ((1642090314575 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082F02LogValue_exact : logI q11EdgeS004G031082F02LogArgument = q11EdgeS004G031082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082F02LogArgument q11EdgeS004G031082F02LogK q11EdgeS004G031082F02LogPositive q11EdgeS004G031082F02LogValue q11EdgeS004G031082F02LogK_exact q11EdgeS004G031082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F02LogArgument = N3.frac (808684147145785306082489407526548962746056601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (808684147145785306082489407526548962746056601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 808684147145785306082489407526548962746056600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F02LogPositive.lo = N3.frac (3284180629147) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082F02LogPositive.hi = N3.frac (1642090314575) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G031082F02LogValue.lo = N3.frac (3284180629147) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082F02LogValue.hi = N3.frac (1642090314575) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3284180629147 : Int) * 1099511627776 = (3284180629147 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082F02LogPositive.lo = q11EdgeS004G031082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1642090314575 : Int) * 549755813888 = (1642090314575 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G031082F02LogPositive.hi = q11EdgeS004G031082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082F02AtanMagnitude : Rat := ((27790678734106353583301 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082F02AtanReduced : Rat := ((6030117962650000000000 : Rat) / 27790678734106353583301)
def q11EdgeS004G031082F02AtanRatio : Rat := ((-3670206883506353583301 : Rat) / 117192832899075414333204)
def q11EdgeS004G031082F02AtanDown : Rat := ((-34434146227 : Rat) / 1099511627776)
def q11EdgeS004G031082F02AtanUp : Rat := ((-17217073113 : Rat) / 549755813888)
def q11EdgeS004G031082F02AtanIndex : Nat := 1
theorem q11EdgeS004G031082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082F02AtanArgument = q11EdgeS004G031082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082F02AtanArgument = N3.frac (27790678734106353583301) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (27790678734106353583301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27790678734106353583301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082F02AtanMagnitude = N3.frac (27790678734106353583301) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27790678734106353583301 : Int) * 6030117962650000000000 = (27790678734106353583301 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082F02AtanArgument = q11EdgeS004G031082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082F02AtanMagnitude = q11EdgeS004G031082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G031082F02AtanMagnitude = N3.frac (27790678734106353583301) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (27790678734106353583301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21760560771456353583300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (27790678734106353583301 : Int) = (6030117962650000000000 : Int) * 1 * (27790678734106353583301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082F02AtanMagnitude) = N3.frac (6030117962650000000000) (27790678734106353583301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082F02AtanReduced = N3.frac (6030117962650000000000) (27790678734106353583301) := rfl
  have hInt14 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 27790678734106353583301 = (6030117962650000000000 : Int) * 27790678734106353583301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082F02AtanMagnitude) = q11EdgeS004G031082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082F02AtanIndex_exact : atIdx q11EdgeS004G031082F02AtanReduced = q11EdgeS004G031082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G031082F02AtanReduced = N3.frac (6030117962650000000000) (27790678734106353583301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27790678734106353583301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27790678734106353583300 rfl
  have hInt12 : (1 : Int) * 27790678734106353583301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20450264967093646416699 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27790678734106353583301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27790678734106353583300 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6030117962650000000000 : Int) * 8 < (3 : Int) * 27790678734106353583301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35131092501119060749902 rfl
  have hBridge25 : q11EdgeS004G031082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G031082F02AtanIndex]
theorem q11EdgeS004G031082F02AtanRatio_exact : (q11EdgeS004G031082F02AtanReduced - (q11EdgeS004G031082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082F02AtanReduced * ((q11EdgeS004G031082F02AtanIndex : Rat) / 4)) = q11EdgeS004G031082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G031082F02AtanReduced = N3.frac (6030117962650000000000) (27790678734106353583301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G031082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G031082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111162714936425414333204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 4 - (1 : Int) * 27790678734106353583301) * (111162714936425414333204 : Int) = (-3670206883506353583301 : Int) * 27790678734106353583301 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082F02AtanReduced - ((q11EdgeS004G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3670206883506353583301) (111162714936425414333204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (1 : Int) * (27790678734106353583301 : Int) = (1507529490662500000000 : Int) * 27790678734106353583301 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082F02AtanReduced * ((q11EdgeS004G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1507529490662500000000) (27790678734106353583301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27790678734106353583301 + (1507529490662500000000 : Int) * 1) * (27790678734106353583301 : Int) = (29298208224768853583301 : Int) * 1 * 27790678734106353583301 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082F02AtanReduced * ((q11EdgeS004G031082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (29298208224768853583301) (27790678734106353583301) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (111162714936425414333204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27790678734106353583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117192832899075414333204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29298208224768853583301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3670206883506353583301 : Int) * 27790678734106353583301 * (117192832899075414333204 : Int) = (-3670206883506353583301 : Int) * 111162714936425414333204 * (29298208224768853583301 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082F02AtanReduced - ((q11EdgeS004G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F02AtanReduced * ((q11EdgeS004G031082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3670206883506353583301) (117192832899075414333204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082F02AtanRatio = N3.frac (-3670206883506353583301) (117192832899075414333204) := rfl
  have hInt35 : (117192832899075414333204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (117192832899075414333204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3670206883506353583301 : Int) * 117192832899075414333204 = (-3670206883506353583301 : Int) * 117192832899075414333204 := rfl
  have hBridge38 : ((q11EdgeS004G031082F02AtanReduced - ((q11EdgeS004G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F02AtanReduced * ((q11EdgeS004G031082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082F02AtanDown_exact : rdn q11EdgeS004G031082F02AtanRatio = q11EdgeS004G031082F02AtanDown := by
  have hBridge1 : q11EdgeS004G031082F02AtanRatio = N3.frac (-3670206883506353583301) (117192832899075414333204) := rfl
  have hInt2 : 0 < (117192832899075414333204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-34434146227 : Int) * 117192832899075414333204 ≤ (-3670206883506353583301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44388315436665316052732 rfl
  have hInt4 : (-3670206883506353583301 : Int) * 1099511627776 < ((-34434146227 : Int)+1) * 117192832899075414333204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72804517462410098280471 rfl
  have hBridge5 : (rdn q11EdgeS004G031082F02AtanRatio) = N3.frac (-34434146227) 1099511627776 := root129_rdn_cert (-34434146227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34434146227 : Int) * 1099511627776 = (-34434146227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082F02AtanRatio) = q11EdgeS004G031082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082F02AtanUp_exact : rup q11EdgeS004G031082F02AtanRatio = q11EdgeS004G031082F02AtanUp := by
  have hBridge1 : q11EdgeS004G031082F02AtanRatio = N3.frac (-3670206883506353583301) (117192832899075414333204) := rfl
  have hInt2 : 0 < (117192832899075414333204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-34434146226 : Int)-1) * 117192832899075414333204 < (-3670206883506353583301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44388315436665316052731 rfl
  have hInt4 : (-3670206883506353583301 : Int) * 1099511627776 ≤ (-34434146226 : Int) * 117192832899075414333204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72804517462410098280472 rfl
  have hBridge5 : (rup q11EdgeS004G031082F02AtanRatio) = N3.frac (-34434146226) 1099511627776 := root129_rup_cert (-34434146226 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F02AtanUp = N3.frac (-17217073113) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34434146226 : Int) * 549755813888 = (-17217073113 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082F02AtanRatio) = q11EdgeS004G031082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082F02AtanH0 : Rat := ((8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G031082F02AtanH1 : Rat := ((2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G031082F02AtanH2 : Rat := ((1223567875451564511395178255019070103938900659469004929561212491452309480413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G031082F02AtanH3 : Rat := ((144578376099963870325070972554419512564935362887599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G031082F02AtanH4 : Rat := ((13287512621923479156748175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F02AtanP1 : Rat := ((1185710426382418335529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082F02AtanP2 : Rat := ((1405909215231976291206846834056770823709841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082F02AtanP3 : Rat := ((1667001215047677759062665400626718006493800041597993684077240889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082F02AtanP4 : Rat := ((1976580721474191435992271869870063672175561867171386837058590417411481845042160245281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082F02AtanP5 : Rat := ((2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082F02AtanP6 : Rat := ((2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082F02AtanH6_exact : hsum (-q11EdgeS004G031082F02AtanDown ^ 2) 6 0 = q11EdgeS004G031082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge8 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (-1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082F02AtanH5_exact : hsum (-q11EdgeS004G031082F02AtanDown ^ 2) 5 1 = q11EdgeS004G031082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge8 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (-1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1185710426382418335529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH6)) = q11EdgeS004G031082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F02AtanDown ^ 2) 5 0 q11EdgeS004G031082F02AtanH6 q11EdgeS004G031082F02AtanH5 q11EdgeS004G031082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_50715f6f8a63dd4b : q11EdgeS004G031082F02AtanH4 = N3.frac (13287512621923479156748175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanH4_exact : hsum (-q11EdgeS004G031082F02AtanDown ^ 2) 4 2 = q11EdgeS004G031082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge8 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (-1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F02AtanH4 = N3.frac (13287512621923479156748175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50715f6f8a63dd4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1185710426382418335529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1185710426382418335529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH5) = N3.frac (-1185710426382418335529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1185710426382418335529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287512621923479156748175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH5)) = N3.frac (13287512621923479156748175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287512621923479156748175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287512621923479156748175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH5)) = q11EdgeS004G031082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F02AtanDown ^ 2) 4 1 q11EdgeS004G031082F02AtanH5 q11EdgeS004G031082F02AtanH4 q11EdgeS004G031082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24eacb89eaca847c : q11EdgeS004G031082F02AtanH3 = N3.frac (144578376099963870325070972554419512564935362887599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanH3_exact : hsum (-q11EdgeS004G031082F02AtanDown ^ 2) 3 3 = q11EdgeS004G031082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge8 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (-1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F02AtanH3 = N3.frac (144578376099963870325070972554419512564935362887599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24eacb89eaca847c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F02AtanH4 = N3.frac (13287512621923479156748175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50715f6f8a63dd4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1185710426382418335529 : Int) * (13287512621923479156748175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15755142256502653870546554927500911571708409575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH4) = N3.frac (-15755142256502653870546554927500911571708409575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15755142256502653870546554927500911571708409575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144578376099963870325070972554419512564935362887599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH4)) = N3.frac (144578376099963870325070972554419512564935362887599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144578376099963870325070972554419512564935362887599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144578376099963870325070972554419512564935362887599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH4)) = q11EdgeS004G031082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F02AtanDown ^ 2) 3 2 q11EdgeS004G031082F02AtanH4 q11EdgeS004G031082F02AtanH3 q11EdgeS004G031082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7885062192e90b8c : q11EdgeS004G031082F02AtanH2 = N3.frac (1223567875451564511395178255019070103938900659469004929561212491452309480413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanH2_exact : hsum (-q11EdgeS004G031082F02AtanDown ^ 2) 2 4 = q11EdgeS004G031082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge8 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (-1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F02AtanH2 = N3.frac (1223567875451564511395178255019070103938900659469004929561212491452309480413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7885062192e90b8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F02AtanH3 = N3.frac (144578376099963870325070972554419512564935362887599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24eacb89eaca847c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1185710426382418335529 : Int) * (144578376099963870325070972554419512564935362887599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-171428087971165801209382599154485505909136213159801683412121208695204871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH3) = N3.frac (-171428087971165801209382599154485505909136213159801683412121208695204871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-171428087971165801209382599154485505909136213159801683412121208695204871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223567875451564511395178255019070103938900659469004929561212491452309480413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH3)) = N3.frac (1223567875451564511395178255019070103938900659469004929561212491452309480413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223567875451564511395178255019070103938900659469004929561212491452309480413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223567875451564511395178255019070103938900659469004929561212491452309480413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH3)) = q11EdgeS004G031082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F02AtanDown ^ 2) 2 3 q11EdgeS004G031082F02AtanH3 q11EdgeS004G031082F02AtanH2 q11EdgeS004G031082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_954bb47ecd1268c5 : q11EdgeS004G031082F02AtanH1 = N3.frac (2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanH1_exact : hsum (-q11EdgeS004G031082F02AtanDown ^ 2) 1 5 = q11EdgeS004G031082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge8 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (-1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F02AtanH1 = N3.frac (2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_954bb47ecd1268c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F02AtanH2 = N3.frac (1223567875451564511395178255019070103938900659469004929561212491452309480413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7885062192e90b8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1185710426382418335529 : Int) * (1223567875451564511395178255019070103938900659469004929561212491452309480413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1450797187309504289509800742811308472905905658212354185734342554445134002004612217320526287493477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH2) = N3.frac (-1450797187309504289509800742811308472905905658212354185734342554445134002004612217320526287493477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1450797187309504289509800742811308472905905658212354185734342554445134002004612217320526287493477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH2)) = N3.frac (2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH2)) = q11EdgeS004G031082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F02AtanDown ^ 2) 1 4 q11EdgeS004G031082F02AtanH2 q11EdgeS004G031082F02AtanH1 q11EdgeS004G031082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e4c83b9f451cbcf : q11EdgeS004G031082F02AtanH0 = N3.frac (8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanH0_exact : hsum (-q11EdgeS004G031082F02AtanDown ^ 2) 0 6 = q11EdgeS004G031082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge8 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (-1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F02AtanH0 = N3.frac (8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e4c83b9f451cbcf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F02AtanH1 = N3.frac (2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_954bb47ecd1268c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1185710426382418335529 : Int) * (2465614229301341640876740269883021383893217817663721595103098714480218649274635223059200684124251803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2923504499119451569001535929765012937523048122258800144977900918513372310746277147579720491593393207318372547525737208787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH1) = N3.frac (-2923504499119451569001535929765012937523048122258800144977900918513372310746277147579720491593393207318372547525737208787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2923504499119451569001535929765012937523048122258800144977900918513372310746277147579720491593393207318372547525737208787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH1)) = N3.frac (8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F02AtanDown ^ 2)) * q11EdgeS004G031082F02AtanH1)) = q11EdgeS004G031082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F02AtanDown ^ 2) 0 5 q11EdgeS004G031082F02AtanH1 q11EdgeS004G031082F02AtanH0 q11EdgeS004G031082F02AtanH1_exact hBridge33
theorem q11EdgeS004G031082F02AtanP0_exact : (q11EdgeS004G031082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_64b0bd1b38d675a4 : q11EdgeS004G031082F02AtanP1 = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanP1_exact : (q11EdgeS004G031082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G031082F02AtanP1 = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64b0bd1b38d675a4
  have hBridge2 : q11EdgeS004G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge10 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1185710426382418335529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F02AtanP0 * (q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1185710426382418335529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1185710426382418335529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F02AtanP0 * (q11EdgeS004G031082F02AtanDown ^ 2)) = q11EdgeS004G031082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02AtanDown ^ 2) 0 q11EdgeS004G031082F02AtanP0 q11EdgeS004G031082F02AtanP1 q11EdgeS004G031082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fdbdb517e9082cb3 : q11EdgeS004G031082F02AtanP2 = N3.frac (1405909215231976291206846834056770823709841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanP2_exact : (q11EdgeS004G031082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G031082F02AtanP2 = N3.frac (1405909215231976291206846834056770823709841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdbdb517e9082cb3
  have hBridge2 : q11EdgeS004G031082F02AtanP1 = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64b0bd1b38d675a4
  have hBridge3 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge10 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1185710426382418335529 : Int) * (1185710426382418335529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1405909215231976291206846834056770823709841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F02AtanP1 * (q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (1405909215231976291206846834056770823709841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1405909215231976291206846834056770823709841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1405909215231976291206846834056770823709841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F02AtanP1 * (q11EdgeS004G031082F02AtanDown ^ 2)) = q11EdgeS004G031082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02AtanDown ^ 2) 1 q11EdgeS004G031082F02AtanP1 q11EdgeS004G031082F02AtanP2 q11EdgeS004G031082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b8178342f2cadd4 : q11EdgeS004G031082F02AtanP3 = N3.frac (1667001215047677759062665400626718006493800041597993684077240889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanP3_exact : (q11EdgeS004G031082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G031082F02AtanP3 = N3.frac (1667001215047677759062665400626718006493800041597993684077240889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b8178342f2cadd4
  have hBridge2 : q11EdgeS004G031082F02AtanP2 = N3.frac (1405909215231976291206846834056770823709841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdbdb517e9082cb3
  have hBridge3 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge10 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1405909215231976291206846834056770823709841 : Int) * (1185710426382418335529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1667001215047677759062665400626718006493800041597993684077240889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F02AtanP2 * (q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (1667001215047677759062665400626718006493800041597993684077240889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1667001215047677759062665400626718006493800041597993684077240889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1667001215047677759062665400626718006493800041597993684077240889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F02AtanP2 * (q11EdgeS004G031082F02AtanDown ^ 2)) = q11EdgeS004G031082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02AtanDown ^ 2) 2 q11EdgeS004G031082F02AtanP2 q11EdgeS004G031082F02AtanP3 q11EdgeS004G031082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27355801ce128777 : q11EdgeS004G031082F02AtanP4 = N3.frac (1976580721474191435992271869870063672175561867171386837058590417411481845042160245281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanP4_exact : (q11EdgeS004G031082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G031082F02AtanP4 = N3.frac (1976580721474191435992271869870063672175561867171386837058590417411481845042160245281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27355801ce128777
  have hBridge2 : q11EdgeS004G031082F02AtanP3 = N3.frac (1667001215047677759062665400626718006493800041597993684077240889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b8178342f2cadd4
  have hBridge3 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge10 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1667001215047677759062665400626718006493800041597993684077240889 : Int) * (1185710426382418335529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1976580721474191435992271869870063672175561867171386837058590417411481845042160245281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F02AtanP3 * (q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (1976580721474191435992271869870063672175561867171386837058590417411481845042160245281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1976580721474191435992271869870063672175561867171386837058590417411481845042160245281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1976580721474191435992271869870063672175561867171386837058590417411481845042160245281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F02AtanP3 * (q11EdgeS004G031082F02AtanDown ^ 2)) = q11EdgeS004G031082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02AtanDown ^ 2) 3 q11EdgeS004G031082F02AtanP3 q11EdgeS004G031082F02AtanP4 q11EdgeS004G031082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7e5f2ff7c4f06b8c : q11EdgeS004G031082F02AtanP5 = N3.frac (2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanP5_exact : (q11EdgeS004G031082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G031082F02AtanP5 = N3.frac (2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e5f2ff7c4f06b8c
  have hBridge2 : q11EdgeS004G031082F02AtanP4 = N3.frac (1976580721474191435992271869870063672175561867171386837058590417411481845042160245281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27355801ce128777
  have hBridge3 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge10 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1976580721474191435992271869870063672175561867171386837058590417411481845042160245281 : Int) * (1185710426382418335529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F02AtanP4 * (q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F02AtanP4 * (q11EdgeS004G031082F02AtanDown ^ 2)) = q11EdgeS004G031082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02AtanDown ^ 2) 4 q11EdgeS004G031082F02AtanP4 q11EdgeS004G031082F02AtanP5 q11EdgeS004G031082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b06c26e38d9795a : q11EdgeS004G031082F02AtanP6 = N3.frac (2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanP6_exact : (q11EdgeS004G031082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G031082F02AtanP6 = N3.frac (2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b06c26e38d9795a
  have hBridge2 : q11EdgeS004G031082F02AtanP5 = N3.frac (2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e5f2ff7c4f06b8c
  have hBridge3 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34434146227 : Int) * (-34434146227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1185710426382418335529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F02AtanDown ^ 2) = (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanDown) := pow_two q11EdgeS004G031082F02AtanDown
  have hBridge10 : (q11EdgeS004G031082F02AtanDown ^ 2) = N3.frac (1185710426382418335529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2343652370038431585120818647614720712365368043331768381093578972391012037453654040266823821536854396888649 : Int) * (1185710426382418335529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F02AtanP5 * (q11EdgeS004G031082F02AtanDown ^ 2)) = N3.frac (2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F02AtanP5 * (q11EdgeS004G031082F02AtanDown ^ 2)) = q11EdgeS004G031082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F02AtanDown ^ 2) 5 q11EdgeS004G031082F02AtanP5 q11EdgeS004G031082F02AtanP6 q11EdgeS004G031082F02AtanP5_exact hBridge19
def q11EdgeS004G031082F02AtanSeries : QI := ⟨((-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391 : Rat) / (3465 * 2 ^ 520)), ((-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G031082F02AtanShifted : QI := ⟨((242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473 : Rat) / (330448150634765625 * 2 ^ 520)), ((242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G031082F02AtanPositive : QI := ⟨((1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529 : Rat) / (330448150634765625 * 2 ^ 520)), ((1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G031082F02AtanValue : QI := ⟨((1492174832727 : Rat) / 1099511627776), ((1492174832729 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e5a3df135de0bb68 : q11EdgeS004G031082F02AtanSeries.lo = N3.frac (-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0faa20aeb0b588a : q11EdgeS004G031082F02AtanSeries.hi = N3.frac (-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanSeries_exact : atser q11EdgeS004G031082F02AtanRatio = q11EdgeS004G031082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082F02AtanRatio q11EdgeS004G031082F02AtanDown q11EdgeS004G031082F02AtanUp q11EdgeS004G031082F02AtanH0 q11EdgeS004G031082F02AtanP6 q11EdgeS004G031082F02AtanSeries
    q11EdgeS004G031082F02AtanDown_exact q11EdgeS004G031082F02AtanUp_exact q11EdgeS004G031082F02AtanH0_exact q11EdgeS004G031082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F02AtanDown = N3.frac (-34434146227) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082F02AtanUp = N3.frac (-17217073113) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082F02AtanH0 = N3.frac (8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e4c83b9f451cbcf
  have hBridge7 : q11EdgeS004G031082F02AtanP6 = N3.frac (2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b06c26e38d9795a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-34434146227 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34434146226 rfl
  have hBridge11 : q11EdgeS004G031082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-34434146227 : Int) * (8944572323072018811588758395060671131614907524031000671813256769494830637977608462244141428624084192718086118338044327339053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-307998711310638981610342068764892984282785288335565993614352920837882631108720669340667374527310398506013825986431044584800804809703031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanH0) = N3.frac (-307998711310638981610342068764892984282785288335565993614352920837882631108720669340667374527310398506013825986431044584800804809703031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G031082F02AtanDown) = N3.frac (34434146227) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-34434146227) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (34434146227 : Int) * (2778893050970433989574154136675638929316450291206662762114220281044346544911585156064226212659256310506423881543056306933510321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (95688809666310088250647417002125894560736366483986957827316776833570065199147746050278181210315230321050716359898527269443088359727708867 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G031082F02AtanDown) * q11EdgeS004G031082F02AtanP6) = N3.frac (95688809666310088250647417002125894560736366483986957827316776833570065199147746050278181210315230321050716359898527269443088359727708867) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (95688809666310088250647417002125894560736366483986957827316776833570065199147746050278181210315230321050716359898527269443088359727708867 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7360677666639237557742109000163530350825874344922073679024367448736158861472903542329090862331940793926978181530655943803314489209823759 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G031082F02AtanDown) * q11EdgeS004G031082F02AtanP6) / (13 : Rat)) = N3.frac (7360677666639237557742109000163530350825874344922073679024367448736158861472903542329090862331940793926978181530655943803314489209823759) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-307998711310638981610342068764892984282785288335565993614352920837882631108720669340667374527310398506013825986431044584800804809703031 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (7360677666639237557742109000163530350825874344922073679024367448736158861472903542329090862331940793926978181530655943803314489209823759 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanH0) - (((-q11EdgeS004G031082F02AtanDown) * q11EdgeS004G031082F02AtanP6) / (13 : Rat))) = N3.frac (-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-307998711310638981610342068764892984282785288335565993614352920837882631108720669340667374527310398506013825986431044584800804809703031 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (7360677666639237557742109000163530350825874344922073679024367448736158861472903542329090862331940793926978181530655943803314489209823759 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-372347594511463787974527768874715140393926220496899005251089665627160102126850057707935999401418291013713395717549518484751516228332874008618198561011202294521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanH0) + (((-q11EdgeS004G031082F02AtanDown) * q11EdgeS004G031082F02AtanP6) / (13 : Rat))) = N3.frac (-372347594511463787974527768874715140393926220496899005251089665627160102126850057707935999401418291013713395717549518484751516228332874008618198561011202294521) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17217073113 : Int) * 1099511627776 - (-34434146227 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G031082F02AtanUp - q11EdgeS004G031082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-372347594511463787974527768874715140393926220496899005251089665627160102126850057707935999401418291013713395717549518484751516228332874008618198561011202294521 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanH0) + (((-q11EdgeS004G031082F02AtanDown) * q11EdgeS004G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F02AtanUp - q11EdgeS004G031082F02AtanDown)) = N3.frac (-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G031082F02AtanSeries.lo = N3.frac (-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a3df135de0bb68
  have hBridge53 : q11EdgeS004G031082F02AtanSeries.hi = N3.frac (-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0faa20aeb0b588a
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanH0) - (((-q11EdgeS004G031082F02AtanDown) * q11EdgeS004G031082F02AtanP6) / (13 : Rat))) = q11EdgeS004G031082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G031082F02AtanDown * q11EdgeS004G031082F02AtanH0) + (((-q11EdgeS004G031082F02AtanDown) * q11EdgeS004G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F02AtanUp - q11EdgeS004G031082F02AtanDown)) = q11EdgeS004G031082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6643570709e81c7e : q11EdgeS004G031082F02AtanShifted.lo = N3.frac (242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d395cba67f6ff883 : q11EdgeS004G031082F02AtanShifted.hi = N3.frac (242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanShifted_exact : atanS q11EdgeS004G031082F02AtanReduced = q11EdgeS004G031082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082F02AtanReduced q11EdgeS004G031082F02AtanRatio q11EdgeS004G031082F02AtanIndex q11EdgeS004G031082F02AtanSeries q11EdgeS004G031082F02AtanShifted
    q11EdgeS004G031082F02AtanIndex_exact q11EdgeS004G031082F02AtanRatio_exact q11EdgeS004G031082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082F02AtanSeries.lo = N3.frac (-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a3df135de0bb68
  have hBridge9 : q11EdgeS004G031082F02AtanSeries.hi = N3.frac (-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0faa20aeb0b588a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-372347594511463788025537265104525056669079035868032270582312974837470072722488924127677580311425512562053995393509868186665475026340319699175167971235280944391 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G031082F02AtanSeries.lo) = N3.frac (242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-372347594500646929247682855792977905992692899247480112686755540589433123261748144632925511527701430366598396037480718168415842280000146772889464652424906834681 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G031082F02AtanSeries.hi) = N3.frac (242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082F02AtanShifted.lo = N3.frac (242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6643570709e81c7e
  have hBridge21 : q11EdgeS004G031082F02AtanShifted.hi = N3.frac (242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d395cba67f6ff883
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G031082F02AtanSeries.lo) = q11EdgeS004G031082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G031082F02AtanSeries.hi) = q11EdgeS004G031082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_181e8eba2f71c2c5 : q11EdgeS004G031082F02AtanPositive.lo = N3.frac (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b5f23296ac34a41 : q11EdgeS004G031082F02AtanPositive.hi = N3.frac (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F02AtanPositive_exact : atanP q11EdgeS004G031082F02AtanMagnitude = q11EdgeS004G031082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082F02AtanMagnitude q11EdgeS004G031082F02AtanReduced q11EdgeS004G031082F02AtanShifted q11EdgeS004G031082F02AtanPositive
    q11EdgeS004G031082F02AtanReduced_exact q11EdgeS004G031082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F02AtanMagnitude = N3.frac (27790678734106353583301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (27790678734106353583301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21760560771456353583300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082F02AtanShifted.lo = N3.frac (242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6643570709e81c7e
  have hBridge24 : q11EdgeS004G031082F02AtanShifted.hi = N3.frac (242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d395cba67f6ff883
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (242352277497408394885495501636999434281748522124091434093529444827233176139210033672106982906898596248478593969305659816293054673042013458419582752546320950650172151481288791 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F02AtanShifted.hi) = N3.frac (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (242352277496376818843163717083099696605242630048612958008496406920297150261801758508377317540325552385557807253710310499577245378788506407010402015315124329659364712818882473 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F02AtanShifted.lo) = N3.frac (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082F02AtanPositive.lo = N3.frac (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_181e8eba2f71c2c5
  have hBridge46 : q11EdgeS004G031082F02AtanPositive.hi = N3.frac (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b5f23296ac34a41
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F02AtanShifted.hi) = q11EdgeS004G031082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F02AtanShifted.lo) = q11EdgeS004G031082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082F02AtanValue_exact : atanI q11EdgeS004G031082F02AtanArgument = q11EdgeS004G031082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082F02AtanArgument q11EdgeS004G031082F02AtanMagnitude q11EdgeS004G031082F02AtanPositive q11EdgeS004G031082F02AtanValue
    q11EdgeS004G031082F02AtanMagnitude_exact q11EdgeS004G031082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F02AtanArgument = N3.frac (27790678734106353583301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (27790678734106353583301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27790678734106353583301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F02AtanPositive.lo = N3.frac (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_181e8eba2f71c2c5
  have hBridge10 : q11EdgeS004G031082F02AtanPositive.hi = N3.frac (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b5f23296ac34a41
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1492174832727 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1111780288541743642054788886795930394744600679246205521305289956882176024485891135633603886772960629026974914867642600201114460892298511376428576456224422651765938243453845504 rfl
  have hInt13 : (1539291797768783676650886700506492754712823232793749070359376887993737374182690093451631936146938892327419623415144578215263038823860455419049938168885597829617898597145327529 : Int) * 1099511627776 < ((1492174832727 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22449557094269515904781343154832711498465789707716428250670502163134335968328597633449200217965161425807321182556964403579318500850777316549758353494361348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS004G031082F02AtanPositive.lo) = N3.frac (1492174832727) 1099511627776 := root129_rdn_cert (1492174832727 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1492174832729 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1111780302620169320853323424814963168118623360992247077509327764480144137076595571597732184567306440924944698984762261252343943031518306460022065009385057508716702187957256191 rfl
  have hInt17 : (1539291797769815252698889634288572558179126976018981361975625258245443009807878170910588153315783034856675675565694556484242759298364960293482587803082540894073597709856327767 : Int) * 1099511627776 ≤ (1492174832729 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22449543015843837106246805135799938124443107961674872046632694565166223377624161669320902423619349527837537065437303352349836361630982232956269800333726491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS004G031082F02AtanPositive.hi) = N3.frac (1492174832729) 1099511627776 := root129_rup_cert (1492174832729 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082F02AtanValue.lo = N3.frac (1492174832727) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G031082F02AtanValue.hi = N3.frac (1492174832729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1492174832727 : Int) * 1099511627776 = (1492174832727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082F02AtanPositive.lo) = q11EdgeS004G031082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1492174832729 : Int) * 1099511627776 = (1492174832729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082F02AtanPositive.hi) = q11EdgeS004G031082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082F02 : EV := ⟨⟨((117804781869 : Rat) / 34359738368), ((3769753019817 : Rat) / 1099511627776)⟩, ⟨((3284180629147 : Rat) / 2199023255552), ((1642090314575 : Rat) / 1099511627776)⟩, ⟨((1492174832727 : Rat) / 1099511627776), ((1492174832729 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G031082F02AtU_exact : edge q11EdgeS004G031082F02U q11EdgeS004G031082Y = q11EdgeS004G031082F02 := by
  refine q11Edge082_exact q11EdgeS004G031082F02U q11EdgeS004G031082Y q11EdgeS004G031082F02LogArgument q11EdgeS004G031082F02AtanArgument q11EdgeS004G031082F02LogValue q11EdgeS004G031082F02AtanValue q11EdgeS004G031082F02
    q11EdgeS004G031082F02LogArgument_exact q11EdgeS004G031082F02AtanArgument_exact q11EdgeS004G031082F02LogValue_exact q11EdgeS004G031082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F02U = N3.frac (27790678734106353583301) (6386789826413462245000) := rfl
  have hBridge5 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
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
  have hInt17 : 0 < (6386789826413462245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6386789826413462244999 rfl
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (27790678734106353583301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27790678734106353583301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082F02LogValue.lo = N3.frac (3284180629147) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082F02LogValue.hi = N3.frac (1642090314575) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3284180629147 : Int) * (2199023255552 : Int) = (3284180629147 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.lo) = N3.frac (3284180629147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1642090314575 : Int) * (1099511627776 : Int) = (1642090314575 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.hi) = N3.frac (1642090314575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082F02AtanValue.lo = N3.frac (1492174832727) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G031082F02AtanValue.hi = N3.frac (1492174832729) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3284180629147 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1085157373595 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.lo) - (1 : Rat)) = N3.frac (1085157373595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2808939871321224941199947726848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27790678734106353583301 : Int) * (1085157373595 : Int) * (2808939871321224941199947726848000 : Int) = (6031451989105054000771466042067419 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.lo) - (1 : Rat))) = N3.frac (6031451989105054000771466042067419) (2808939871321224941199947726848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (1492174832727 : Int) * (10972421372348534926562295808 : Int) = (14059359784752096536947734375 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082F02AtanValue.lo) = N3.frac (14059359784752096536947734375) (10972421372348534926562295808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2808939871321224941199947726848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2808939871321224941199947726848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6031451989105054000771466042067419 : Int) * 10972421372348534926562295808 + (14059359784752096536947734375 : Int) * 2808939871321224941199947726848000) * (2808939871321224941199947726848000 : Int) = (9630648094001590714230086042067419 : Int) * 2808939871321224941199947726848000 * 10972421372348534926562295808 := rfl
  have hBridge57 : ((q11EdgeS004G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F02AtanValue.lo)) = N3.frac (9630648094001590714230086042067419) (2808939871321224941199947726848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1642090314575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (542578686799 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.hi) - (1 : Rat)) = N3.frac (542578686799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27790678734106353583301 : Int) * (542578686799 : Int) * (7022349678303062352999869317120000 : Int) = (15078629972804321020029824635543499 : Int) * 6386789826413462245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.hi) - (1 : Rat))) = N3.frac (15078629972804321020029824635543499) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (1492174832729 : Int) * (10972421372348534926562295808 : Int) = (14059359784770940655581015625 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082F02AtanValue.hi) = N3.frac (14059359784770940655581015625) (10972421372348534926562295808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15078629972804321020029824635543499 : Int) * 10972421372348534926562295808 + (14059359784770940655581015625 : Int) * 7022349678303062352999869317120000) * (7022349678303062352999869317120000 : Int) = (24076620235057723039601674635543499 : Int) * 7022349678303062352999869317120000 * 10972421372348534926562295808 := rfl
  have hBridge77 : ((q11EdgeS004G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F02AtanValue.hi)) = N3.frac (24076620235057723039601674635543499) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2808939871321224941199947726848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3769753019808 : Int) * 2808939871321224941199947726848000 ≤ (9630648094001590714230086042067419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1238210842298172289091959619846144 rfl
  have hInt80 : (9630648094001590714230086042067419 : Int) * 1099511627776 < ((3769753019808 : Int)+1) * 2808939871321224941199947726848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570729029023052652107988107001855 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F02AtanValue.lo))) = N3.frac (3769753019808) 1099511627776 := root129_rdn_cert (3769753019808 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7022349678303062352999869317120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3769753019817 : Int)-1) * 7022349678303062352999869317120000 < (24076620235057723039601674635543499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6011360930815844315482383894708223 rfl
  have hInt84 : (24076620235057723039601674635543499 : Int) * 1099511627776 ≤ (3769753019817 : Int) * 7022349678303062352999869317120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1010988747487218037517485422411776 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F02AtanValue.hi))) = N3.frac (3769753019817) 1099511627776 := root129_rup_cert (3769753019817 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082F02.g.lo = N3.frac (117804781869) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3769753019808 : Int) * 34359738368 = (117804781869 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F02AtanValue.lo))) = q11EdgeS004G031082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082F02.g.hi = N3.frac (3769753019817) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3769753019817 : Int) * 1099511627776 = (3769753019817 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F02AtanValue.hi))) = q11EdgeS004G031082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082F02.l.lo = N3.frac (3284180629147) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3284180629147 : Int) * 2199023255552 = (3284180629147 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.lo) = q11EdgeS004G031082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082F02.l.hi = N3.frac (1642090314575) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1642090314575 : Int) * 1099511627776 = (1642090314575 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F02LogValue.hi) = q11EdgeS004G031082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082F02.a.lo = N3.frac (1492174832727) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1492174832727 : Int) * 1099511627776 = (1492174832727 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G031082F02AtanValue.lo = q11EdgeS004G031082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082F02.a.hi = N3.frac (1492174832729) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1492174832729 : Int) * 1099511627776 = (1492174832729 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G031082F02AtanValue.hi = q11EdgeS004G031082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082F02_exact : edge (q11EdgeS004G031082X + frequencyEdge 2) q11EdgeS004G031082Y = q11EdgeS004G031082F02 := by
  rw [q11EdgeS004G031082F02U_exact]
  exact q11EdgeS004G031082F02AtU_exact

end Li2Lean.P0.Q11Data
end
