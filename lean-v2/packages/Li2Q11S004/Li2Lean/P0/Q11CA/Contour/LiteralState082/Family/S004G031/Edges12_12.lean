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
def q11EdgeS004G031082F03U : Rat := ((34177468560519815828301 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082F03LogArgument : Rat := ((1204461679848794638652788279928472254712546601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082F03AtanArgument : Rat := ((34177468560519815828301 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082F03U_exact : q11EdgeS004G031082X + frequencyEdge 3 = q11EdgeS004G031082F03U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 2 + (7 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (34177468560519815828301 : Int) * 6386789826413462245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G031082X + frequencyEdge 3) = N3.frac (34177468560519815828301) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082F03U = N3.frac (34177468560519815828301) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34177468560519815828301 : Int) * 6386789826413462245000 = (34177468560519815828301 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X + frequencyEdge 3) = q11EdgeS004G031082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082F03LogArgument_exact : q11EdgeS004G031082F03U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082F03LogArgument := by
  have hBridge1 : q11EdgeS004G031082F03U = N3.frac (34177468560519815828301) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34177468560519815828301 : Int) * (34177468560519815828301 : Int) * (40791084286778503195773189768040440025000000 : Int) = (1168099357205320451857765779928472254712546601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082F03U * q11EdgeS004G031082F03U) = N3.frac (1168099357205320451857765779928472254712546601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03U ^ 2) = (q11EdgeS004G031082F03U * q11EdgeS004G031082F03U) := pow_two q11EdgeS004G031082F03U
  have hBridge8 : (q11EdgeS004G031082F03U ^ 2) = N3.frac (1168099357205320451857765779928472254712546601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1168099357205320451857765779928472254712546601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (1204461679848794638652788279928472254712546601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082F03U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (1204461679848794638652788279928472254712546601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082F03LogArgument = N3.frac (1204461679848794638652788279928472254712546601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1204461679848794638652788279928472254712546601 : Int) * 40791084286778503195773189768040440025000000 = (1204461679848794638652788279928472254712546601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082F03U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082F03AtanArgument_exact : q11EdgeS004G031082F03U / q11EdgeS004G031082Y = q11EdgeS004G031082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G031082F03U = N3.frac (34177468560519815828301) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34177468560519815828301 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (34177468560519815828301 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082F03U / q11EdgeS004G031082Y) = N3.frac (34177468560519815828301) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082F03AtanArgument = N3.frac (34177468560519815828301) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34177468560519815828301 : Int) * 6030117962650000000000 = (34177468560519815828301 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082F03U / q11EdgeS004G031082Y) = q11EdgeS004G031082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082F03LogK : Int := 5
def q11EdgeS004G031082F03LogDown : Rat := ((7926247265 : Rat) / 8589934592)
def q11EdgeS004G031082F03LogUp : Rat := ((1014559649921 : Rat) / 1099511627776)
def q11EdgeS004G031082F03LogY : Rat := ((-663687327 : Rat) / 16516181857)
theorem q11EdgeS004G031082F03LogK_exact : logRed q11EdgeS004G031082F03LogArgument = q11EdgeS004G031082F03LogK := by
  have hBridge1 : q11EdgeS004G031082F03LogArgument = N3.frac (1204461679848794638652788279928472254712546601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16609645479823096399898055835040184438013401 : Int) * 1204461679848794638652788279928472254712546601 + (-490442503456694073172923919909813729959251123 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082F03LogArgument.num = (1204461679848794638652788279928472254712546601 : Int) ∧ q11EdgeS004G031082F03LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (16609645479823096399898055835040184438013401) (-490442503456694073172923919909813729959251123) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1204461679848794638652788279928472254712546601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1204461679848794638652788279928472254712546601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1204461679848794638652788279928472254712546601 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1204461679848794638652788279928472254712546601 : Int) * 1 * (1305314697176912102264742072577294080800000000 : Int) = (1204461679848794638652788279928472254712546601 : Int) * 40791084286778503195773189768040440025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082F03LogArgument / pow2z (5 : Int)) = N3.frac (1204461679848794638652788279928472254712546601) (1305314697176912102264742072577294080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1204461679848794638652788279928472254712546601 : Int) * 3 ≤ (4 : Int) * 1305314697176912102264742072577294080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1607873749161264493100603450523759559062360197 rfl
  have hBridge42 : (q11EdgeS004G031082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1305314697176912102264742072577294080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305314697176912102264742072577294080799999999 rfl
  have hInt45 : (2 : Int) * 1305314697176912102264742072577294080800000000 ≤ (1204461679848794638652788279928472254712546601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1002755645192559711428880694630828602537639803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G031082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1204461679848794638652788279928472254712546601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G031082F03LogDown_exact : rdn (q11EdgeS004G031082F03LogArgument / pow2z q11EdgeS004G031082F03LogK) = q11EdgeS004G031082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogArgument = N3.frac (1204461679848794638652788279928472254712546601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305314697176912102264742072577294080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1204461679848794638652788279928472254712546601 : Int) * 1 * (1305314697176912102264742072577294080800000000 : Int) = (1204461679848794638652788279928472254712546601 : Int) * 40791084286778503195773189768040440025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F03LogArgument / pow2z q11EdgeS004G031082F03LogK) = N3.frac (1204461679848794638652788279928472254712546601) (1305314697176912102264742072577294080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1305314697176912102264742072577294080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1014559649920 : Int) * 1305314697176912102264742072577294080800000000 ≤ (1204461679848794638652788279928472254712546601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1124815916341013032134962870508806699765989376 rfl
  have hInt18 : (1204461679848794638652788279928472254712546601 : Int) * 1099511627776 < ((1014559649920 : Int)+1) * 1305314697176912102264742072577294080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180498780835899070129779202068487381034010623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082F03LogArgument / pow2z q11EdgeS004G031082F03LogK)) = N3.frac (1014559649920) 1099511627776 := root129_rdn_cert (1014559649920 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F03LogDown = N3.frac (7926247265) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1014559649920 : Int) * 8589934592 = (7926247265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082F03LogArgument / pow2z q11EdgeS004G031082F03LogK)) = q11EdgeS004G031082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F03LogUp_exact : rup (q11EdgeS004G031082F03LogArgument / pow2z q11EdgeS004G031082F03LogK) = q11EdgeS004G031082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogArgument = N3.frac (1204461679848794638652788279928472254712546601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305314697176912102264742072577294080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1204461679848794638652788279928472254712546601 : Int) * 1 * (1305314697176912102264742072577294080800000000 : Int) = (1204461679848794638652788279928472254712546601 : Int) * 40791084286778503195773189768040440025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F03LogArgument / pow2z q11EdgeS004G031082F03LogK) = N3.frac (1204461679848794638652788279928472254712546601) (1305314697176912102264742072577294080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1305314697176912102264742072577294080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1014559649921 : Int)-1) * 1305314697176912102264742072577294080800000000 < (1204461679848794638652788279928472254712546601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124815916341013032134962870508806699765989375 rfl
  have hInt18 : (1204461679848794638652788279928472254712546601 : Int) * 1099511627776 ≤ (1014559649921 : Int) * 1305314697176912102264742072577294080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180498780835899070129779202068487381034010624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082F03LogArgument / pow2z q11EdgeS004G031082F03LogK)) = N3.frac (1014559649921) 1099511627776 := root129_rup_cert (1014559649921 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F03LogUp = N3.frac (1014559649921) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1014559649921 : Int) * 1099511627776 = (1014559649921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082F03LogArgument / pow2z q11EdgeS004G031082F03LogK)) = q11EdgeS004G031082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F03LogY_exact : logCoordinate q11EdgeS004G031082F03LogDown = q11EdgeS004G031082F03LogY := by
  have hBridge1 : q11EdgeS004G031082F03LogDown = N3.frac (7926247265) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((7926247265 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-663687327 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082F03LogDown - (1 : Rat)) = N3.frac (-663687327) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((7926247265 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (16516181857 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082F03LogDown + (1 : Rat)) = N3.frac (16516181857) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-663687327 : Int) * 8589934592 * (16516181857 : Int) = (-663687327 : Int) * 8589934592 * (16516181857 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082F03LogDown - (1 : Rat)) / (q11EdgeS004G031082F03LogDown + (1 : Rat))) = N3.frac (-663687327) (16516181857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082F03LogDown = ((q11EdgeS004G031082F03LogDown - (1 : Rat)) / (q11EdgeS004G031082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082F03LogDown = N3.frac (-663687327) (16516181857) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt23 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-663687327 : Int) * 16516181857 = (-663687327 : Int) * 16516181857 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082F03LogDown = q11EdgeS004G031082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082F03LogH0 : Rat := ((83117634585556707689163575377241436219359675288943215838435481043397501472279247322922173404775285751444 : Rat) / 83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695)
def q11EdgeS004G031082F03LogH1 : Rat := ((304832304435990088476994231410198424565888089716307680634833185669661418967771774743 : Rat) / 913610734343015044290979509531459799155757838450315744180759241561986393926398048165)
def q11EdgeS004G031082F03LogH2 : Rat := ((223538265990948176912830181814995396870449836737941933771147424 : Rat) / 1116402053217551293116925358770337304329611047250546294405256695)
def q11EdgeS004G031082F03LogH3 : Rat := ((117079022567660461353203433061632635838673 : Rat) / 818523796346128045266330707427500438121611)
def q11EdgeS004G031082F03LogH4 : Rat := ((3004591222280639297300 : Rat) / 27005642050216100876451)
def q11EdgeS004G031082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F03LogP1 : Rat := ((440480868020404929 : Rat) / 272784263133495968449)
def q11EdgeS004G031082F03LogP2 : Rat := ((194023395092009385675213105127495041 : Rat) / 74411254213284367751484609766136403465601)
def q11EdgeS004G031082F03LogP3 : Rat := ((85463593486394267667556034613570606795371660259457089 : Rat) / 20298219149410023511216824704915223715083837222737205352822849)
def q11EdgeS004G031082F03LogP4 : Rat := ((37645077843029971769604155062987101950323457961833240027679595479591681 : Rat) / 5537034753594030571460481875948241207004592960304943904125813585224159963190291201)
def q11EdgeS004G031082F03LogP5 : Rat := ((16581936564993554855677233957381930482048211987001928125390344215344180112968897199795649 : Rat) / 1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249)
def q11EdgeS004G031082F03LogP6 : Rat := ((7304025811607652695525520113674366952065022151251743558517274925055276445908536601337099220713461032353921 : Rat) / 412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801)
theorem q11EdgeS004G031082F03LogH6_exact : hsum (q11EdgeS004G031082F03LogY ^ 2) 6 0 = q11EdgeS004G031082F03LogH6 := by
  have hBridge1 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt2 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge6 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge8 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082F03LogH5_exact : hsum (q11EdgeS004G031082F03LogY ^ 2) 5 1 = q11EdgeS004G031082F03LogH5 := by
  have hBridge1 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt2 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge6 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge8 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (440480868020404929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 272784263133495968449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH6)) = q11EdgeS004G031082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 5 0 q11EdgeS004G031082F03LogH6 q11EdgeS004G031082F03LogH5 q11EdgeS004G031082F03LogH6_exact hBridge32
theorem q11EdgeS004G031082F03LogH4_exact : hsum (q11EdgeS004G031082F03LogY ^ 2) 4 2 = q11EdgeS004G031082F03LogH4 := by
  have hBridge1 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt2 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge6 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge8 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogH4 = N3.frac (3004591222280639297300) (27005642050216100876451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3000626894468455652939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (440480868020404929 : Int) * (1 : Int) * (3000626894468455652939 : Int) = (440480868020404929 : Int) * 272784263133495968449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH5) = N3.frac (440480868020404929) (3000626894468455652939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3000626894468455652939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27005642050216100876451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3000626894468455652939 + (440480868020404929 : Int) * 9) * (27005642050216100876451 : Int) = (3004591222280639297300 : Int) * 9 * 3000626894468455652939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH5)) = N3.frac (3004591222280639297300) (27005642050216100876451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27005642050216100876451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27005642050216100876451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3004591222280639297300 : Int) * 27005642050216100876451 = (3004591222280639297300 : Int) * 27005642050216100876451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH5)) = q11EdgeS004G031082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 4 1 q11EdgeS004G031082F03LogH5 q11EdgeS004G031082F03LogH4 q11EdgeS004G031082F03LogH5_exact hBridge32
theorem q11EdgeS004G031082F03LogH3_exact : hsum (q11EdgeS004G031082F03LogY ^ 2) 3 3 = q11EdgeS004G031082F03LogH3 := by
  have hBridge1 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt2 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge6 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge8 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogH3 = N3.frac (117079022567660461353203433061632635838673) (818523796346128045266330707427500438121611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F03LogH4 = N3.frac (3004591222280639297300) (27005642050216100876451) := rfl
  have hInt19 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27005642050216100876451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (818523796346128045266330707427500438121611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (440480868020404929 : Int) * (3004591222280639297300 : Int) * (818523796346128045266330707427500438121611 : Int) = (147051661070740600870474857704001821300 : Int) * 272784263133495968449 * 27005642050216100876451 := rfl
  have hBridge23 : ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH4) = N3.frac (147051661070740600870474857704001821300) (818523796346128045266330707427500438121611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (818523796346128045266330707427500438121611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (818523796346128045266330707427500438121611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 818523796346128045266330707427500438121611 + (147051661070740600870474857704001821300 : Int) * 7) * (818523796346128045266330707427500438121611 : Int) = (117079022567660461353203433061632635838673 : Int) * 7 * 818523796346128045266330707427500438121611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH4)) = N3.frac (117079022567660461353203433061632635838673) (818523796346128045266330707427500438121611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (818523796346128045266330707427500438121611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (818523796346128045266330707427500438121611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117079022567660461353203433061632635838673 : Int) * 818523796346128045266330707427500438121611 = (117079022567660461353203433061632635838673 : Int) * 818523796346128045266330707427500438121611 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH4)) = q11EdgeS004G031082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 3 2 q11EdgeS004G031082F03LogH4 q11EdgeS004G031082F03LogH3 q11EdgeS004G031082F03LogH4_exact hBridge32
theorem q11EdgeS004G031082F03LogH2_exact : hsum (q11EdgeS004G031082F03LogY ^ 2) 2 4 = q11EdgeS004G031082F03LogH2 := by
  have hBridge1 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt2 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge6 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge8 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogH2 = N3.frac (223538265990948176912830181814995396870449836737941933771147424) (1116402053217551293116925358770337304329611047250546294405256695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F03LogH3 = N3.frac (117079022567660461353203433061632635838673) (818523796346128045266330707427500438121611) := rfl
  have hInt19 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (818523796346128045266330707427500438121611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223280410643510258623385071754067460865922209450109258881051339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (440480868020404929 : Int) * (117079022567660461353203433061632635838673 : Int) * (223280410643510258623385071754067460865922209450109258881051339 : Int) = (51571069487583657889022012185587200905525457566534978019217 : Int) * 272784263133495968449 * 818523796346128045266330707427500438121611 := rfl
  have hBridge23 : ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH3) = N3.frac (51571069487583657889022012185587200905525457566534978019217) (223280410643510258623385071754067460865922209450109258881051339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223280410643510258623385071754067460865922209450109258881051339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1116402053217551293116925358770337304329611047250546294405256695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223280410643510258623385071754067460865922209450109258881051339 + (51571069487583657889022012185587200905525457566534978019217 : Int) * 5) * (1116402053217551293116925358770337304329611047250546294405256695 : Int) = (223538265990948176912830181814995396870449836737941933771147424 : Int) * 5 * 223280410643510258623385071754067460865922209450109258881051339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH3)) = N3.frac (223538265990948176912830181814995396870449836737941933771147424) (1116402053217551293116925358770337304329611047250546294405256695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1116402053217551293116925358770337304329611047250546294405256695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1116402053217551293116925358770337304329611047250546294405256695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223538265990948176912830181814995396870449836737941933771147424 : Int) * 1116402053217551293116925358770337304329611047250546294405256695 = (223538265990948176912830181814995396870449836737941933771147424 : Int) * 1116402053217551293116925358770337304329611047250546294405256695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH3)) = q11EdgeS004G031082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 2 3 q11EdgeS004G031082F03LogH3 q11EdgeS004G031082F03LogH2 q11EdgeS004G031082F03LogH3_exact hBridge32
theorem q11EdgeS004G031082F03LogH1_exact : hsum (q11EdgeS004G031082F03LogY ^ 2) 1 5 = q11EdgeS004G031082F03LogH1 := by
  have hBridge1 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt2 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge6 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge8 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogH1 = N3.frac (304832304435990088476994231410198424565888089716307680634833185669661418967771774743) (913610734343015044290979509531459799155757838450315744180759241561986393926398048165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F03LogH2 = N3.frac (223538265990948176912830181814995396870449836737941933771147424) (1116402053217551293116925358770337304329611047250546294405256695) := rfl
  have hInt19 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1116402053217551293116925358770337304329611047250546294405256695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304536911447671681430326503177153266385252612816771914726919747187328797975466016055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (440480868020404929 : Int) * (223538265990948176912830181814995396870449836737941933771147424 : Int) * (304536911447671681430326503177153266385252612816771914726919747187328797975466016055 : Int) = (98464329439469015555909411015052726878492299845255302637812827444206997435252896 : Int) * 272784263133495968449 * 1116402053217551293116925358770337304329611047250546294405256695 := rfl
  have hBridge23 : ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH2) = N3.frac (98464329439469015555909411015052726878492299845255302637812827444206997435252896) (304536911447671681430326503177153266385252612816771914726919747187328797975466016055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304536911447671681430326503177153266385252612816771914726919747187328797975466016055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (913610734343015044290979509531459799155757838450315744180759241561986393926398048165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304536911447671681430326503177153266385252612816771914726919747187328797975466016055 + (98464329439469015555909411015052726878492299845255302637812827444206997435252896 : Int) * 3) * (913610734343015044290979509531459799155757838450315744180759241561986393926398048165 : Int) = (304832304435990088476994231410198424565888089716307680634833185669661418967771774743 : Int) * 3 * 304536911447671681430326503177153266385252612816771914726919747187328797975466016055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH2)) = N3.frac (304832304435990088476994231410198424565888089716307680634833185669661418967771774743) (913610734343015044290979509531459799155757838450315744180759241561986393926398048165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (913610734343015044290979509531459799155757838450315744180759241561986393926398048165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (913610734343015044290979509531459799155757838450315744180759241561986393926398048165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304832304435990088476994231410198424565888089716307680634833185669661418967771774743 : Int) * 913610734343015044290979509531459799155757838450315744180759241561986393926398048165 = (304832304435990088476994231410198424565888089716307680634833185669661418967771774743 : Int) * 913610734343015044290979509531459799155757838450315744180759241561986393926398048165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH2)) = q11EdgeS004G031082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 1 4 q11EdgeS004G031082F03LogH2 q11EdgeS004G031082F03LogH1 q11EdgeS004G031082F03LogH2_exact hBridge32
theorem q11EdgeS004G031082F03LogH0_exact : hsum (q11EdgeS004G031082F03LogY ^ 2) 0 6 = q11EdgeS004G031082F03LogH0 := by
  have hBridge1 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt2 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge6 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge8 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F03LogH0 = N3.frac (83117634585556707689163575377241436219359675288943215838435481043397501472279247322922173404775285751444) (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F03LogH1 = N3.frac (304832304435990088476994231410198424565888089716307680634833185669661418967771774743) (913610734343015044290979509531459799155757838450315744180759241561986393926398048165) := rfl
  have hInt19 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (913610734343015044290979509531459799155757838450315744180759241561986393926398048165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (440480868020404929 : Int) * (304832304435990088476994231410198424565888089716307680634833185669661418967771774743 : Int) * (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 : Int) = (44757599352875082046888659960877950510116525892759961071235000341495356391156344690924584425278302749 : Int) * 272784263133495968449 * 913610734343015044290979509531459799155757838450315744180759241561986393926398048165 := rfl
  have hBridge23 : ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH1) = N3.frac (44757599352875082046888659960877950510116525892759961071235000341495356391156344690924584425278302749) (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 + (44757599352875082046888659960877950510116525892759961071235000341495356391156344690924584425278302749 : Int) * 1) * (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 : Int) = (83117634585556707689163575377241436219359675288943215838435481043397501472279247322922173404775285751444 : Int) * 1 * 83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH1)) = N3.frac (83117634585556707689163575377241436219359675288943215838435481043397501472279247322922173404775285751444) (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83117634585556707689163575377241436219359675288943215838435481043397501472279247322922173404775285751444 : Int) * 83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 = (83117634585556707689163575377241436219359675288943215838435481043397501472279247322922173404775285751444 : Int) * 83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F03LogY ^ 2) * q11EdgeS004G031082F03LogH1)) = q11EdgeS004G031082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 0 5 q11EdgeS004G031082F03LogH1 q11EdgeS004G031082F03LogH0 q11EdgeS004G031082F03LogH1_exact hBridge32
theorem q11EdgeS004G031082F03LogP0_exact : (q11EdgeS004G031082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F03LogP0 := by
  have hBridge1 : q11EdgeS004G031082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082F03LogP1_exact : (q11EdgeS004G031082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F03LogP1 := by
  have hBridge1 : q11EdgeS004G031082F03LogP1 = N3.frac (440480868020404929) (272784263133495968449) := rfl
  have hBridge2 : q11EdgeS004G031082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt4 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge8 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge10 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (440480868020404929 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 1 * 272784263133495968449 := rfl
  have hBridge15 : (q11EdgeS004G031082F03LogP0 * (q11EdgeS004G031082F03LogY ^ 2)) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (440480868020404929 : Int) * 272784263133495968449 = (440480868020404929 : Int) * 272784263133495968449 := rfl
  have hBridge19 : (q11EdgeS004G031082F03LogP0 * (q11EdgeS004G031082F03LogY ^ 2)) = q11EdgeS004G031082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 0 q11EdgeS004G031082F03LogP0 q11EdgeS004G031082F03LogP1 q11EdgeS004G031082F03LogP0_exact hBridge19
theorem q11EdgeS004G031082F03LogP2_exact : (q11EdgeS004G031082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F03LogP2 := by
  have hBridge1 : q11EdgeS004G031082F03LogP2 = N3.frac (194023395092009385675213105127495041) (74411254213284367751484609766136403465601) := rfl
  have hBridge2 : q11EdgeS004G031082F03LogP1 = N3.frac (440480868020404929) (272784263133495968449) := rfl
  have hBridge3 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt4 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge8 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge10 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge9.trans hBridge8
  have hInt11 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74411254213284367751484609766136403465601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (440480868020404929 : Int) * (440480868020404929 : Int) * (74411254213284367751484609766136403465601 : Int) = (194023395092009385675213105127495041 : Int) * 272784263133495968449 * 272784263133495968449 := rfl
  have hBridge15 : (q11EdgeS004G031082F03LogP1 * (q11EdgeS004G031082F03LogY ^ 2)) = N3.frac (194023395092009385675213105127495041) (74411254213284367751484609766136403465601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74411254213284367751484609766136403465601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74411254213284367751484609766136403465601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194023395092009385675213105127495041 : Int) * 74411254213284367751484609766136403465601 = (194023395092009385675213105127495041 : Int) * 74411254213284367751484609766136403465601 := rfl
  have hBridge19 : (q11EdgeS004G031082F03LogP1 * (q11EdgeS004G031082F03LogY ^ 2)) = q11EdgeS004G031082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 1 q11EdgeS004G031082F03LogP1 q11EdgeS004G031082F03LogP2 q11EdgeS004G031082F03LogP1_exact hBridge19
theorem q11EdgeS004G031082F03LogP3_exact : (q11EdgeS004G031082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F03LogP3 := by
  have hBridge1 : q11EdgeS004G031082F03LogP3 = N3.frac (85463593486394267667556034613570606795371660259457089) (20298219149410023511216824704915223715083837222737205352822849) := rfl
  have hBridge2 : q11EdgeS004G031082F03LogP2 = N3.frac (194023395092009385675213105127495041) (74411254213284367751484609766136403465601) := rfl
  have hBridge3 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt4 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge8 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge10 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge9.trans hBridge8
  have hInt11 : (74411254213284367751484609766136403465601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20298219149410023511216824704915223715083837222737205352822849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194023395092009385675213105127495041 : Int) * (440480868020404929 : Int) * (20298219149410023511216824704915223715083837222737205352822849 : Int) = (85463593486394267667556034613570606795371660259457089 : Int) * 74411254213284367751484609766136403465601 * 272784263133495968449 := rfl
  have hBridge15 : (q11EdgeS004G031082F03LogP2 * (q11EdgeS004G031082F03LogY ^ 2)) = N3.frac (85463593486394267667556034613570606795371660259457089) (20298219149410023511216824704915223715083837222737205352822849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20298219149410023511216824704915223715083837222737205352822849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20298219149410023511216824704915223715083837222737205352822849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85463593486394267667556034613570606795371660259457089 : Int) * 20298219149410023511216824704915223715083837222737205352822849 = (85463593486394267667556034613570606795371660259457089 : Int) * 20298219149410023511216824704915223715083837222737205352822849 := rfl
  have hBridge19 : (q11EdgeS004G031082F03LogP2 * (q11EdgeS004G031082F03LogY ^ 2)) = q11EdgeS004G031082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 2 q11EdgeS004G031082F03LogP2 q11EdgeS004G031082F03LogP3 q11EdgeS004G031082F03LogP2_exact hBridge19
theorem q11EdgeS004G031082F03LogP4_exact : (q11EdgeS004G031082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F03LogP4 := by
  have hBridge1 : q11EdgeS004G031082F03LogP4 = N3.frac (37645077843029971769604155062987101950323457961833240027679595479591681) (5537034753594030571460481875948241207004592960304943904125813585224159963190291201) := rfl
  have hBridge2 : q11EdgeS004G031082F03LogP3 = N3.frac (85463593486394267667556034613570606795371660259457089) (20298219149410023511216824704915223715083837222737205352822849) := rfl
  have hBridge3 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt4 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge8 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge10 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge9.trans hBridge8
  have hInt11 : (20298219149410023511216824704915223715083837222737205352822849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5537034753594030571460481875948241207004592960304943904125813585224159963190291201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85463593486394267667556034613570606795371660259457089 : Int) * (440480868020404929 : Int) * (5537034753594030571460481875948241207004592960304943904125813585224159963190291201 : Int) = (37645077843029971769604155062987101950323457961833240027679595479591681 : Int) * 20298219149410023511216824704915223715083837222737205352822849 * 272784263133495968449 := rfl
  have hBridge15 : (q11EdgeS004G031082F03LogP3 * (q11EdgeS004G031082F03LogY ^ 2)) = N3.frac (37645077843029971769604155062987101950323457961833240027679595479591681) (5537034753594030571460481875948241207004592960304943904125813585224159963190291201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5537034753594030571460481875948241207004592960304943904125813585224159963190291201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5537034753594030571460481875948241207004592960304943904125813585224159963190291201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37645077843029971769604155062987101950323457961833240027679595479591681 : Int) * 5537034753594030571460481875948241207004592960304943904125813585224159963190291201 = (37645077843029971769604155062987101950323457961833240027679595479591681 : Int) * 5537034753594030571460481875948241207004592960304943904125813585224159963190291201 := rfl
  have hBridge19 : (q11EdgeS004G031082F03LogP3 * (q11EdgeS004G031082F03LogY ^ 2)) = q11EdgeS004G031082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 3 q11EdgeS004G031082F03LogP3 q11EdgeS004G031082F03LogP4 q11EdgeS004G031082F03LogP3_exact hBridge19
theorem q11EdgeS004G031082F03LogP5_exact : (q11EdgeS004G031082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F03LogP5 := by
  have hBridge1 : q11EdgeS004G031082F03LogP5 = N3.frac (16581936564993554855677233957381930482048211987001928125390344215344180112968897199795649) (1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249) := rfl
  have hBridge2 : q11EdgeS004G031082F03LogP4 = N3.frac (37645077843029971769604155062987101950323457961833240027679595479591681) (5537034753594030571460481875948241207004592960304943904125813585224159963190291201) := rfl
  have hBridge3 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt4 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge8 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge10 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge9.trans hBridge8
  have hInt11 : (5537034753594030571460481875948241207004592960304943904125813585224159963190291201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37645077843029971769604155062987101950323457961833240027679595479591681 : Int) * (440480868020404929 : Int) * (1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249 : Int) = (16581936564993554855677233957381930482048211987001928125390344215344180112968897199795649 : Int) * 5537034753594030571460481875948241207004592960304943904125813585224159963190291201 * 272784263133495968449 := rfl
  have hBridge15 : (q11EdgeS004G031082F03LogP4 * (q11EdgeS004G031082F03LogY ^ 2)) = N3.frac (16581936564993554855677233957381930482048211987001928125390344215344180112968897199795649) (1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16581936564993554855677233957381930482048211987001928125390344215344180112968897199795649 : Int) * 1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249 = (16581936564993554855677233957381930482048211987001928125390344215344180112968897199795649 : Int) * 1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249 := rfl
  have hBridge19 : (q11EdgeS004G031082F03LogP4 * (q11EdgeS004G031082F03LogY ^ 2)) = q11EdgeS004G031082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 4 q11EdgeS004G031082F03LogP4 q11EdgeS004G031082F03LogP5 q11EdgeS004G031082F03LogP4_exact hBridge19
theorem q11EdgeS004G031082F03LogP6_exact : (q11EdgeS004G031082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F03LogP6 := by
  have hBridge1 : q11EdgeS004G031082F03LogP6 = N3.frac (7304025811607652695525520113674366952065022151251743558517274925055276445908536601337099220713461032353921) (412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801) := rfl
  have hBridge2 : q11EdgeS004G031082F03LogP5 = N3.frac (16581936564993554855677233957381930482048211987001928125390344215344180112968897199795649) (1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249) := rfl
  have hBridge3 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hInt4 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge8 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge10 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge9.trans hBridge8
  have hInt11 : (1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16581936564993554855677233957381930482048211987001928125390344215344180112968897199795649 : Int) * (440480868020404929 : Int) * (412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801 : Int) = (7304025811607652695525520113674366952065022151251743558517274925055276445908536601337099220713461032353921 : Int) * 1510415945203706047402121576677828332160901068419099197770259018964654656652510745058749978551818317249 * 272784263133495968449 := rfl
  have hBridge15 : (q11EdgeS004G031082F03LogP5 * (q11EdgeS004G031082F03LogY ^ 2)) = N3.frac (7304025811607652695525520113674366952065022151251743558517274925055276445908536601337099220713461032353921) (412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7304025811607652695525520113674366952065022151251743558517274925055276445908536601337099220713461032353921 : Int) * 412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801 = (7304025811607652695525520113674366952065022151251743558517274925055276445908536601337099220713461032353921 : Int) * 412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801 := rfl
  have hBridge19 : (q11EdgeS004G031082F03LogP5 * (q11EdgeS004G031082F03LogY ^ 2)) = q11EdgeS004G031082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03LogY ^ 2) 5 q11EdgeS004G031082F03LogP5 q11EdgeS004G031082F03LogP6 q11EdgeS004G031082F03LogP5_exact hBridge19
def q11EdgeS004G031082F03LogPositive : QI := ⟨((1861101810513 : Rat) / 549755813888), ((3722203621029 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082F03LogPositive_exact : logPos q11EdgeS004G031082F03LogArgument q11EdgeS004G031082F03LogK = q11EdgeS004G031082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082F03LogArgument q11EdgeS004G031082F03LogK q11EdgeS004G031082F03LogDown q11EdgeS004G031082F03LogUp q11EdgeS004G031082F03LogY q11EdgeS004G031082F03LogH0 q11EdgeS004G031082F03LogP6 q11EdgeS004G031082F03LogPositive
    q11EdgeS004G031082F03LogDown_exact q11EdgeS004G031082F03LogUp_exact q11EdgeS004G031082F03LogY_exact q11EdgeS004G031082F03LogH0_exact q11EdgeS004G031082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F03LogDown = N3.frac (7926247265) (8589934592) := rfl
  have hBridge5 : q11EdgeS004G031082F03LogUp = N3.frac (1014559649921) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082F03LogY = N3.frac (-663687327) (16516181857) := rfl
  have hBridge7 : q11EdgeS004G031082F03LogH0 = N3.frac (83117634585556707689163575377241436219359675288943215838435481043397501472279247322922173404775285751444) (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695) := rfl
  have hBridge8 : q11EdgeS004G031082F03LogP6 = N3.frac (7304025811607652695525520113674366952065022151251743558517274925055276445908536601337099220713461032353921) (412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (7926247265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7926247264 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (16516181857 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16516181856 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-663687327 : Int) * 1 < (0 : Int) * 16516181857 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663687326 rfl
  have hBridge16 : q11EdgeS004G031082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082F03LogY) = N3.frac (663687327) (16516181857) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-663687327) (16516181857))
  have hInt18 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-663687327 : Int) * (83117634585556707689163575377241436219359675288943215838435481043397501472279247322922173404775285751444 : Int) * (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 : Int) = (-55164120724650884133141320207884385438067808544106675574595308275651658750615578253322123096045798436037054750188 : Int) * 16516181857 * 83072876986203832607116686717280558268849558763050455877364246043056006115888090978231248820350007448695 := rfl
  have hBridge22 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0) = N3.frac (-55164120724650884133141320207884385438067808544106675574595308275651658750615578253322123096045798436037054750188) (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-55164120724650884133141320207884385438067808544106675574595308275651658750615578253322123096045798436037054750188 : Int) * (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 : Int) = (-110328241449301768266282640415768770876135617088213351149190616551303317501231156506644246192091596872074109500376 : Int) * 1 * 1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) = N3.frac (-110328241449301768266282640415768770876135617088213351149190616551303317501231156506644246192091596872074109500376) (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6804959272031534785074313820644010574724212651881161546115712618798864368358120551923573011341221050230668474920032991134617057599457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (663687327 : Int) * (7304025811607652695525520113674366952065022151251743558517274925055276445908536601337099220713461032353921 : Int) * (6804959272031534785074313820644010574724212651881161546115712618798864368358120551923573011341221050230668474920032991134617057599457 : Int) = (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167 : Int) * 16516181857 * 412017700637475778375011254312323510444876100632606490808737806621916052710736421381096506979519936768801617278052776476801 := rfl
  have hBridge32 : ((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) = N3.frac (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167) (6804959272031534785074313820644010574724212651881161546115712618798864368358120551923573011341221050230668474920032991134617057599457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (16516181857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-663687327 : Int) * (-663687327 : Int) * (272784263133495968449 : Int) = (440480868020404929 : Int) * 16516181857 * 16516181857 := rfl
  have hBridge37 : (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) = N3.frac (440480868020404929) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082F03LogY ^ 2) = (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogY) := pow_two q11EdgeS004G031082F03LogY
  have hBridge39 : (q11EdgeS004G031082F03LogY ^ 2) = N3.frac (440480868020404929) (272784263133495968449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 272784263133495968449 - (440480868020404929 : Int) * 1) * (272784263133495968449 : Int) = (272343782265475563520 : Int) * 1 * 272784263133495968449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2)) = N3.frac (272343782265475563520) (272784263133495968449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6804959272031534785074313820644010574724212651881161546115712618798864368358120551923573011341221050230668474920032991134617057599457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (272784263133495968449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6793970902202000116484484213344220787540591790638984179152062332226754654499519094244752904462199152806770912391378135409147363983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (272343782265475563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167 : Int) * 272784263133495968449 * (6793970902202000116484484213344220787540591790638984179152062332226754654499519094244752904462199152806770912391378135409147363983360 : Int) = (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167 : Int) * 6804959272031534785074313820644010574724212651881161546115712618798864368358120551923573011341221050230668474920032991134617057599457 * (272343782265475563520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))) = N3.frac (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167) (6793970902202000116484484213344220787540591790638984179152062332226754654499519094244752904462199152806770912391378135409147363983360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6793970902202000116484484213344220787540591790638984179152062332226754654499519094244752904462199152806770912391378135409147363983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167 : Int) * (3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680 : Int) = (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167 : Int) * 1 * 6793970902202000116484484213344220787540591790638984179152062332226754654499519094244752904462199152806770912391378135409147363983360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2)))) = N3.frac (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167) (3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G031082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G031082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G031082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1014559649921 : Int) * 8589934592 - (7926247265 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge71 : (q11EdgeS004G031082F03LogUp - q11EdgeS004G031082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1014559649920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7926247265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 8589934592 * (1014559649920 : Int) = (1 : Int) * 1099511627776 * (7926247265 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082F03LogUp - q11EdgeS004G031082F03LogDown) / q11EdgeS004G031082F03LogDown) = N3.frac (1) (1014559649920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-110328241449301768266282640415768770876135617088213351149190616551303317501231156506644246192091596872074109500376 : Int) * 3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680 - (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167 : Int) * 1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615) * (37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480 : Int) = (-3004721056700145743308583620973810180401247254328816133294988469041929354688338064008501438329666164111040486288607223582628236239189 : Int) * 1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 * 3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) = N3.frac (-3004721056700145743308583620973810180401247254328816133294988469041929354688338064008501438329666164111040486288607223582628236239189) (37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3004721056700145743308583620973810180401247254328816133294988469041929354688338064008501438329666164111040486288607223582628236239189 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480) * (712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 : Int) = (2412774615748587089244170445473580890853859988541442853078247845675419320920049147751894514131121593789184597358754380141850742641962931202351417791 : Int) * 37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) + ((q11EdgeS004G031082F03LogK : Rat) * L2.lo)) = N3.frac (2412774615748587089244170445473580890853859988541442853078247845675419320920049147751894514131121593789184597358754380141850742641962931202351417791) (712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7473367992422200128132932634678642866294650969702882597067268565449430119949471003669228194908419068087448003630515948950062100381696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-110328241449301768266282640415768770876135617088213351149190616551303317501231156506644246192091596872074109500376 : Int) * 3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680 + (4847589367244888590237677304529276750833171681760059386441798278334061751631096743423084007729099985481634346459167 : Int) * 1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615) * (7473367992422200128132932634678642866294650969702882597067268565449430119949471003669228194908419068087448003630515948950062100381696 : Int) = (-600944211340029127332323508317252239034469310936945522993042294064124570593755188131828580489107561760638463249681508597334522827503 : Int) * 1372046743688332579409525630241902044858804410704749301337302377476805649046111927657028333717117445413951217326615 * 3396985451101000058242242106672110393770295895319492089576031166113377327249759547122376452231099576403385456195689067704573681991680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) = N3.frac (-600944211340029127332323508317252239034469310936945522993042294064124570593755188131828580489107561760638463249681508597334522827503) (7473367992422200128132932634678642866294650969702882597067268565449430119949471003669228194908419068087448003630515948950062100381696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7473367992422200128132932634678642866294650969702882597067268565449430119949471003669228194908419068087448003630515948950062100381696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1014559649920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-600944211340029127332323508317252239034469310936945522993042294064124570593755188131828580489107561760638463249681508597334522827503 : Int) * 1014559649920 + (1 : Int) * 7473367992422200128132932634678642866294650969702882597067268565449430119949471003669228194908419068087448003630515948950062100381696) * (37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480 : Int) = (-3004721056663315037332088273802915972842579318112827053204977404313606835617988895276636000412772467566564856601882632608190114291371 : Int) * 7473367992422200128132932634678642866294650969702882597067268565449430119949471003669228194908419068087448003630515948950062100381696 * 1014559649920 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) + ((q11EdgeS004G031082F03LogUp - q11EdgeS004G031082F03LogDown) / q11EdgeS004G031082F03LogDown)) = N3.frac (-3004721056663315037332088273802915972842579318112827053204977404313606835617988895276636000412772467566564856601882632608190114291371) (37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3004721056663315037332088273802915972842579318112827053204977404313606835617988895276636000412772467566564856601882632608190114291371 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480) * (712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 : Int) = (2412774615749289579214631900761160412238327900301447948593448982054106122525217125711872640483729902040302424479715284600404520757017651102935668289 : Int) * 37366839962111000640664663173393214331473254848514412985336342827247150599747355018346140974542095340437240018152579744750310501908480 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) + ((q11EdgeS004G031082F03LogUp - q11EdgeS004G031082F03LogDown) / q11EdgeS004G031082F03LogDown)) + ((q11EdgeS004G031082F03LogK : Rat) * L2.hi)) = N3.frac (2412774615749289579214631900761160412238327900301447948593448982054106122525217125711872640483729902040302424479715284600404520757017651102935668289) (712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3722203621026 : Int) * 712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 ≤ (2412774615748587089244170445473580890853859988541442853078247845675419320920049147751894514131121593789184597358754380141850742641962931202351417791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 663707342490160045700782522360051166901464709662612673093804431951113330134041996131162758777457853752571101390269257825675560549708214163856162816 rfl
  have hInt115 : (2412774615748587089244170445473580890853859988541442853078247845675419320920049147751894514131121593789184597358754380141850742641962931202351417791 : Int) * 1099511627776 < ((3722203621026 : Int)+1) * 712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49008568652399018032598046590472482914538228579620850949018269069073105560602073890392969649324665405548863555573098756018289050291785836143837183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) + ((q11EdgeS004G031082F03LogK : Rat) * L2.lo))) = N3.frac (3722203621026) 1099511627776 := root129_rdn_cert (3722203621026 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3722203621029 : Int)-1) * 712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 < (2412774615749289579214631900761160412238327900301447948593448982054106122525217125711872640483729902040302424479715284600404520757017651102935668289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10671411123430779346423136938318650152194457151304436783054216096153559430795343399014050452026684776214881980265046780827950552838372648774795263 rfl
  have hInt119 : (2412774615749289579214631900761160412238327900301447948593448982054106122525217125711872640483729902040302424479715284600404520757017651102935668289 : Int) * 1099511627776 ≤ (3722203621029 : Int) * 712715911142559063733380568950523649816002938242233524042822701020186435694644070021555728426782519158119964945842356581693849600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 702044500019128284386957432012204999663808481090929087259768484924032876263848726622541677974755834381905082965577309800865899047161627351225204736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) + ((q11EdgeS004G031082F03LogUp - q11EdgeS004G031082F03LogDown) / q11EdgeS004G031082F03LogDown)) + ((q11EdgeS004G031082F03LogK : Rat) * L2.hi))) = N3.frac (3722203621029) 1099511627776 := root129_rup_cert (3722203621029 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082F03LogPositive.lo = N3.frac (1861101810513) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G031082F03LogPositive.hi = N3.frac (3722203621029) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3722203621026 : Int) * 549755813888 = (1861101810513 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) + ((q11EdgeS004G031082F03LogK : Rat) * L2.lo))) = q11EdgeS004G031082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3722203621029 : Int) * 1099511627776 = (3722203621029 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082F03LogY * q11EdgeS004G031082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F03LogY) * q11EdgeS004G031082F03LogP6) / ((1 : Rat) - (q11EdgeS004G031082F03LogY ^ 2))))) + ((q11EdgeS004G031082F03LogUp - q11EdgeS004G031082F03LogDown) / q11EdgeS004G031082F03LogDown)) + ((q11EdgeS004G031082F03LogK : Rat) * L2.hi))) = q11EdgeS004G031082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082F03LogValue : QI := ⟨((1861101810513 : Rat) / 549755813888), ((3722203621029 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082F03LogValue_exact : logI q11EdgeS004G031082F03LogArgument = q11EdgeS004G031082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082F03LogArgument q11EdgeS004G031082F03LogK q11EdgeS004G031082F03LogPositive q11EdgeS004G031082F03LogValue q11EdgeS004G031082F03LogK_exact q11EdgeS004G031082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F03LogArgument = N3.frac (1204461679848794638652788279928472254712546601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (1204461679848794638652788279928472254712546601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1204461679848794638652788279928472254712546600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F03LogPositive.lo = N3.frac (1861101810513) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G031082F03LogPositive.hi = N3.frac (3722203621029) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G031082F03LogValue.lo = N3.frac (1861101810513) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G031082F03LogValue.hi = N3.frac (3722203621029) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1861101810513 : Int) * 549755813888 = (1861101810513 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G031082F03LogPositive.lo = q11EdgeS004G031082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3722203621029 : Int) * 1099511627776 = (3722203621029 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G031082F03LogPositive.hi = q11EdgeS004G031082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082F03AtanMagnitude : Rat := ((34177468560519815828301 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082F03AtanReduced : Rat := ((6030117962650000000000 : Rat) / 34177468560519815828301)
def q11EdgeS004G031082F03AtanRatio : Rat := ((-10056996709919815828301 : Rat) / 142739992204729263313204)
def q11EdgeS004G031082F03AtanDown : Rat := ((-77468021767 : Rat) / 1099511627776)
def q11EdgeS004G031082F03AtanUp : Rat := ((-38734010883 : Rat) / 549755813888)
def q11EdgeS004G031082F03AtanIndex : Nat := 1
theorem q11EdgeS004G031082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082F03AtanArgument = q11EdgeS004G031082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082F03AtanArgument = N3.frac (34177468560519815828301) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (34177468560519815828301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34177468560519815828301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082F03AtanMagnitude = N3.frac (34177468560519815828301) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34177468560519815828301 : Int) * 6030117962650000000000 = (34177468560519815828301 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082F03AtanArgument = q11EdgeS004G031082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082F03AtanMagnitude = q11EdgeS004G031082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G031082F03AtanMagnitude = N3.frac (34177468560519815828301) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (34177468560519815828301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28147350597869815828300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (34177468560519815828301 : Int) = (6030117962650000000000 : Int) * 1 * (34177468560519815828301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082F03AtanMagnitude) = N3.frac (6030117962650000000000) (34177468560519815828301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082F03AtanReduced = N3.frac (6030117962650000000000) (34177468560519815828301) := rfl
  have hInt14 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 34177468560519815828301 = (6030117962650000000000 : Int) * 34177468560519815828301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082F03AtanMagnitude) = q11EdgeS004G031082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082F03AtanIndex_exact : atIdx q11EdgeS004G031082F03AtanReduced = q11EdgeS004G031082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G031082F03AtanReduced = N3.frac (6030117962650000000000) (34177468560519815828301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (34177468560519815828301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34177468560519815828300 rfl
  have hInt12 : (1 : Int) * 34177468560519815828301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14063475140680184171699 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (34177468560519815828301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34177468560519815828300 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6030117962650000000000 : Int) * 8 < (3 : Int) * 34177468560519815828301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54291461980359447484902 rfl
  have hBridge25 : q11EdgeS004G031082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G031082F03AtanIndex]
theorem q11EdgeS004G031082F03AtanRatio_exact : (q11EdgeS004G031082F03AtanReduced - (q11EdgeS004G031082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082F03AtanReduced * ((q11EdgeS004G031082F03AtanIndex : Rat) / 4)) = q11EdgeS004G031082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G031082F03AtanReduced = N3.frac (6030117962650000000000) (34177468560519815828301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G031082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G031082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136709874242079263313204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 4 - (1 : Int) * 34177468560519815828301) * (136709874242079263313204 : Int) = (-10056996709919815828301 : Int) * 34177468560519815828301 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082F03AtanReduced - ((q11EdgeS004G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10056996709919815828301) (136709874242079263313204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (1 : Int) * (34177468560519815828301 : Int) = (1507529490662500000000 : Int) * 34177468560519815828301 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082F03AtanReduced * ((q11EdgeS004G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1507529490662500000000) (34177468560519815828301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 34177468560519815828301 + (1507529490662500000000 : Int) * 1) * (34177468560519815828301 : Int) = (35684998051182315828301 : Int) * 1 * 34177468560519815828301 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082F03AtanReduced * ((q11EdgeS004G031082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (35684998051182315828301) (34177468560519815828301) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136709874242079263313204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34177468560519815828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142739992204729263313204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35684998051182315828301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10056996709919815828301 : Int) * 34177468560519815828301 * (142739992204729263313204 : Int) = (-10056996709919815828301 : Int) * 136709874242079263313204 * (35684998051182315828301 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082F03AtanReduced - ((q11EdgeS004G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F03AtanReduced * ((q11EdgeS004G031082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10056996709919815828301) (142739992204729263313204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082F03AtanRatio = N3.frac (-10056996709919815828301) (142739992204729263313204) := rfl
  have hInt35 : (142739992204729263313204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (142739992204729263313204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10056996709919815828301 : Int) * 142739992204729263313204 = (-10056996709919815828301 : Int) * 142739992204729263313204 := rfl
  have hBridge38 : ((q11EdgeS004G031082F03AtanReduced - ((q11EdgeS004G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F03AtanReduced * ((q11EdgeS004G031082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082F03AtanDown_exact : rdn q11EdgeS004G031082F03AtanRatio = q11EdgeS004G031082F03AtanDown := by
  have hBridge1 : q11EdgeS004G031082F03AtanRatio = N3.frac (-10056996709919815828301) (142739992204729263313204) := rfl
  have hInt2 : 0 < (142739992204729263313204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-77468021767 : Int) * 142739992204729263313204 ≤ (-10056996709919815828301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75563702875799772022892 rfl
  have hInt4 : (-10056996709919815828301 : Int) * 1099511627776 < ((-77468021767 : Int)+1) * 142739992204729263313204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67176289328929491290311 rfl
  have hBridge5 : (rdn q11EdgeS004G031082F03AtanRatio) = N3.frac (-77468021767) 1099511627776 := root129_rdn_cert (-77468021767 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77468021767 : Int) * 1099511627776 = (-77468021767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082F03AtanRatio) = q11EdgeS004G031082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082F03AtanUp_exact : rup q11EdgeS004G031082F03AtanRatio = q11EdgeS004G031082F03AtanUp := by
  have hBridge1 : q11EdgeS004G031082F03AtanRatio = N3.frac (-10056996709919815828301) (142739992204729263313204) := rfl
  have hInt2 : 0 < (142739992204729263313204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-77468021766 : Int)-1) * 142739992204729263313204 < (-10056996709919815828301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75563702875799772022891 rfl
  have hInt4 : (-10056996709919815828301 : Int) * 1099511627776 ≤ (-77468021766 : Int) * 142739992204729263313204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67176289328929491290312 rfl
  have hBridge5 : (rup q11EdgeS004G031082F03AtanRatio) = N3.frac (-77468021766) 1099511627776 := root129_rup_cert (-77468021766 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F03AtanUp = N3.frac (-38734010883) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77468021766 : Int) * 549755813888 = (-38734010883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082F03AtanRatio) = q11EdgeS004G031082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082F03AtanH0 : Rat := ((8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G031082F03AtanH1 : Rat := ((2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G031082F03AtanH2 : Rat := ((1220100114464170398684035273226390841213815289775510902149658732202075761813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G031082F03AtanH3 : Rat := ((144132286853907516877575525168081625598214323805919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G031082F03AtanH4 : Rat := ((13244172366192489449547335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F03AtanP1 : Rat := ((6001294396492385802289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082F03AtanP2 : Rat := ((36015534433370909128136323123183782197639521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082F03AtanP3 : Rat := ((216139824981667410156952201988978766745150010578802487109598663569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082F03AtanP4 : Rat := ((1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082F03AtanP5 : Rat := ((7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082F03AtanP6 : Rat := ((46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082F03AtanH6_exact : hsum (-q11EdgeS004G031082F03AtanDown ^ 2) 6 0 = q11EdgeS004G031082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge8 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (-6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082F03AtanH5_exact : hsum (-q11EdgeS004G031082F03AtanDown ^ 2) 5 1 = q11EdgeS004G031082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge8 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (-6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6001294396492385802289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH6)) = q11EdgeS004G031082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F03AtanDown ^ 2) 5 0 q11EdgeS004G031082F03AtanH6 q11EdgeS004G031082F03AtanH5 q11EdgeS004G031082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1cc7b73930eaf8ad : q11EdgeS004G031082F03AtanH4 = N3.frac (13244172366192489449547335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanH4_exact : hsum (-q11EdgeS004G031082F03AtanDown ^ 2) 4 2 = q11EdgeS004G031082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge8 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (-6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F03AtanH4 = N3.frac (13244172366192489449547335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cc7b73930eaf8ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6001294396492385802289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6001294396492385802289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH5) = N3.frac (-6001294396492385802289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6001294396492385802289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13244172366192489449547335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH5)) = N3.frac (13244172366192489449547335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13244172366192489449547335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13244172366192489449547335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH5)) = q11EdgeS004G031082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F03AtanDown ^ 2) 4 1 q11EdgeS004G031082F03AtanH5 q11EdgeS004G031082F03AtanH4 q11EdgeS004G031082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cb5fd064854bd685 : q11EdgeS004G031082F03AtanH3 = N3.frac (144132286853907516877575525168081625598214323805919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanH3_exact : hsum (-q11EdgeS004G031082F03AtanDown ^ 2) 3 3 = q11EdgeS004G031082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge8 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (-6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F03AtanH3 = N3.frac (144132286853907516877575525168081625598214323805919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb5fd064854bd685
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F03AtanH4 = N3.frac (13244172366192489449547335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cc7b73930eaf8ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6001294396492385802289 : Int) * (13244172366192489449547335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-79482177407410289227039038690056192531856849815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH4) = N3.frac (-79482177407410289227039038690056192531856849815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-79482177407410289227039038690056192531856849815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144132286853907516877575525168081625598214323805919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH4)) = N3.frac (144132286853907516877575525168081625598214323805919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144132286853907516877575525168081625598214323805919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144132286853907516877575525168081625598214323805919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH4)) = q11EdgeS004G031082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F03AtanDown ^ 2) 3 2 q11EdgeS004G031082F03AtanH4 q11EdgeS004G031082F03AtanH3 q11EdgeS004G031082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b69f63e54273179c : q11EdgeS004G031082F03AtanH2 = N3.frac (1220100114464170398684035273226390841213815289775510902149658732202075761813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanH2_exact : hsum (-q11EdgeS004G031082F03AtanDown ^ 2) 2 4 = q11EdgeS004G031082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge8 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (-6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F03AtanH2 = N3.frac (1220100114464170398684035273226390841213815289775510902149658732202075761813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b69f63e54273179c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F03AtanH3 = N3.frac (144132286853907516877575525168081625598214323805919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb5fd064854bd685
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6001294396492385802289 : Int) * (144132286853907516877575525168081625598214323805919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-864980285449988343437978957690338050926210151858607165722873058741948591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH3) = N3.frac (-864980285449988343437978957690338050926210151858607165722873058741948591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-864980285449988343437978957690338050926210151858607165722873058741948591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220100114464170398684035273226390841213815289775510902149658732202075761813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH3)) = N3.frac (1220100114464170398684035273226390841213815289775510902149658732202075761813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220100114464170398684035273226390841213815289775510902149658732202075761813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220100114464170398684035273226390841213815289775510902149658732202075761813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH3)) = q11EdgeS004G031082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F03AtanDown ^ 2) 2 3 q11EdgeS004G031082F03AtanH3 q11EdgeS004G031082F03AtanH2 q11EdgeS004G031082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b04ab9b8585a8e87 : q11EdgeS004G031082F03AtanH1 = N3.frac (2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanH1_exact : hsum (-q11EdgeS004G031082F03AtanDown ^ 2) 1 5 = q11EdgeS004G031082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge8 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (-6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F03AtanH1 = N3.frac (2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b04ab9b8585a8e87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F03AtanH2 = N3.frac (1220100114464170398684035273226390841213815289775510902149658732202075761813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b69f63e54273179c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6001294396492385802289 : Int) * (1220100114464170398684035273226390841213815289775510902149658732202075761813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7322179980093544330144927934980711892505747312187835723154421257136607898538661373599454874189957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH2) = N3.frac (-7322179980093544330144927934980711892505747312187835723154421257136607898538661373599454874189957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7322179980093544330144927934980711892505747312187835723154421257136607898538661373599454874189957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH2)) = N3.frac (2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH2)) = q11EdgeS004G031082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F03AtanDown ^ 2) 1 4 q11EdgeS004G031082F03AtanH2 q11EdgeS004G031082F03AtanH1 q11EdgeS004G031082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23e26a8c9ec97e68 : q11EdgeS004G031082F03AtanH0 = N3.frac (8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanH0_exact : hsum (-q11EdgeS004G031082F03AtanDown ^ 2) 0 6 = q11EdgeS004G031082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge8 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (-6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F03AtanH0 = N3.frac (8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23e26a8c9ec97e68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F03AtanH1 = N3.frac (2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b04ab9b8585a8e87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6001294396492385802289 : Int) * (2459742846508557600836105142690851980473617976009746113565678635777527175378101173902921755537555323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14761640961564037350843667424089244998763618961978598742040537969839835321906372493629672132967615565461421414185077534347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH1) = N3.frac (-14761640961564037350843667424089244998763618961978598742040537969839835321906372493629672132967615565461421414185077534347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14761640961564037350843667424089244998763618961978598742040537969839835321906372493629672132967615565461421414185077534347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH1)) = N3.frac (8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F03AtanDown ^ 2)) * q11EdgeS004G031082F03AtanH1)) = q11EdgeS004G031082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F03AtanDown ^ 2) 0 5 q11EdgeS004G031082F03AtanH1 q11EdgeS004G031082F03AtanH0 q11EdgeS004G031082F03AtanH1_exact hBridge33
theorem q11EdgeS004G031082F03AtanP0_exact : (q11EdgeS004G031082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G031082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e39a47fea8c9d861 : q11EdgeS004G031082F03AtanP1 = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanP1_exact : (q11EdgeS004G031082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G031082F03AtanP1 = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e39a47fea8c9d861
  have hBridge2 : q11EdgeS004G031082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge10 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6001294396492385802289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F03AtanP0 * (q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6001294396492385802289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6001294396492385802289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F03AtanP0 * (q11EdgeS004G031082F03AtanDown ^ 2)) = q11EdgeS004G031082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03AtanDown ^ 2) 0 q11EdgeS004G031082F03AtanP0 q11EdgeS004G031082F03AtanP1 q11EdgeS004G031082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6366f94272f0136e : q11EdgeS004G031082F03AtanP2 = N3.frac (36015534433370909128136323123183782197639521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanP2_exact : (q11EdgeS004G031082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G031082F03AtanP2 = N3.frac (36015534433370909128136323123183782197639521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6366f94272f0136e
  have hBridge2 : q11EdgeS004G031082F03AtanP1 = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e39a47fea8c9d861
  have hBridge3 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge10 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6001294396492385802289 : Int) * (6001294396492385802289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36015534433370909128136323123183782197639521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F03AtanP1 * (q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (36015534433370909128136323123183782197639521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36015534433370909128136323123183782197639521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36015534433370909128136323123183782197639521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F03AtanP1 * (q11EdgeS004G031082F03AtanDown ^ 2)) = q11EdgeS004G031082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03AtanDown ^ 2) 1 q11EdgeS004G031082F03AtanP1 q11EdgeS004G031082F03AtanP2 q11EdgeS004G031082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_721b5f811b91d301 : q11EdgeS004G031082F03AtanP3 = N3.frac (216139824981667410156952201988978766745150010578802487109598663569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanP3_exact : (q11EdgeS004G031082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G031082F03AtanP3 = N3.frac (216139824981667410156952201988978766745150010578802487109598663569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_721b5f811b91d301
  have hBridge2 : q11EdgeS004G031082F03AtanP2 = N3.frac (36015534433370909128136323123183782197639521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6366f94272f0136e
  have hBridge3 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge10 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36015534433370909128136323123183782197639521 : Int) * (6001294396492385802289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (216139824981667410156952201988978766745150010578802487109598663569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F03AtanP2 * (q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (216139824981667410156952201988978766745150010578802487109598663569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216139824981667410156952201988978766745150010578802487109598663569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (216139824981667410156952201988978766745150010578802487109598663569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F03AtanP2 * (q11EdgeS004G031082F03AtanDown ^ 2)) = q11EdgeS004G031082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03AtanDown ^ 2) 2 q11EdgeS004G031082F03AtanP2 q11EdgeS004G031082F03AtanP3 q11EdgeS004G031082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_723c215e0e9330ff : q11EdgeS004G031082F03AtanP4 = N3.frac (1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanP4_exact : (q11EdgeS004G031082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G031082F03AtanP4 = N3.frac (1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_723c215e0e9330ff
  have hBridge2 : q11EdgeS004G031082F03AtanP3 = N3.frac (216139824981667410156952201988978766745150010578802487109598663569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_721b5f811b91d301
  have hBridge3 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge10 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216139824981667410156952201988978766745150010578802487109598663569 : Int) * (6001294396492385802289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F03AtanP3 * (q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F03AtanP3 * (q11EdgeS004G031082F03AtanDown ^ 2)) = q11EdgeS004G031082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03AtanDown ^ 2) 3 q11EdgeS004G031082F03AtanP3 q11EdgeS004G031082F03AtanP4 q11EdgeS004G031082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01301b5881745b6c : q11EdgeS004G031082F03AtanP5 = N3.frac (7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanP5_exact : (q11EdgeS004G031082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G031082F03AtanP5 = N3.frac (7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01301b5881745b6c
  have hBridge2 : q11EdgeS004G031082F03AtanP4 = N3.frac (1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_723c215e0e9330ff
  have hBridge3 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge10 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1297118720521325612440953082703414064018028410265504563440197197358057377958224261109441 : Int) * (6001294396492385802289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F03AtanP4 * (q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F03AtanP4 * (q11EdgeS004G031082F03AtanDown ^ 2)) = q11EdgeS004G031082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03AtanDown ^ 2) 4 q11EdgeS004G031082F03AtanP4 q11EdgeS004G031082F03AtanP5 q11EdgeS004G031082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8899e419c20337b0 : q11EdgeS004G031082F03AtanP6 = N3.frac (46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanP6_exact : (q11EdgeS004G031082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G031082F03AtanP6 = N3.frac (46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8899e419c20337b0
  have hBridge2 : q11EdgeS004G031082F03AtanP5 = N3.frac (7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01301b5881745b6c
  have hBridge3 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77468021767 : Int) * (-77468021767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6001294396492385802289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F03AtanDown ^ 2) = (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanDown) := pow_two q11EdgeS004G031082F03AtanDown
  have hBridge10 : (q11EdgeS004G031082F03AtanDown ^ 2) = N3.frac (6001294396492385802289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7784391309050004438301133696142466315725707444446044334434657629610707942680661533551784973524792328017310449 : Int) * (6001294396492385802289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F03AtanP5 * (q11EdgeS004G031082F03AtanDown ^ 2)) = N3.frac (46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F03AtanP5 * (q11EdgeS004G031082F03AtanDown ^ 2)) = q11EdgeS004G031082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F03AtanDown ^ 2) 5 q11EdgeS004G031082F03AtanP5 q11EdgeS004G031082F03AtanP6 q11EdgeS004G031082F03AtanP5_exact hBridge19
def q11EdgeS004G031082F03AtanSeries : QI := ⟨((-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183 : Rat) / (45045 * 2 ^ 520)), ((-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G031082F03AtanShifted : QI := ⟨((2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082F03AtanPositive : QI := ⟨((20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082F03AtanValue : QI := ⟨((1535092151997 : Rat) / 1099511627776), ((1535092151999 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e408328103b0199e : q11EdgeS004G031082F03AtanSeries.lo = N3.frac (-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f6e5bbb9f3ea169 : q11EdgeS004G031082F03AtanSeries.hi = N3.frac (-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanSeries_exact : atser q11EdgeS004G031082F03AtanRatio = q11EdgeS004G031082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082F03AtanRatio q11EdgeS004G031082F03AtanDown q11EdgeS004G031082F03AtanUp q11EdgeS004G031082F03AtanH0 q11EdgeS004G031082F03AtanP6 q11EdgeS004G031082F03AtanSeries
    q11EdgeS004G031082F03AtanDown_exact q11EdgeS004G031082F03AtanUp_exact q11EdgeS004G031082F03AtanH0_exact q11EdgeS004G031082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F03AtanDown = N3.frac (-77468021767) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082F03AtanUp = N3.frac (-38734010883) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082F03AtanH0 = N3.frac (8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23e26a8c9ec97e68
  have hBridge7 : q11EdgeS004G031082F03AtanP6 = N3.frac (46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8899e419c20337b0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-77468021767 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77468021766 rfl
  have hBridge11 : q11EdgeS004G031082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-77468021767 : Int) * (8932734186609574225806916263566346899553666953191280873216194132443504174966448366898091476982709970359943069471384987013493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-692001246407095536055412362245104070663296434114490716800922894349031062324056198581542952809653755466491994530690045357598288046702131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanH0) = N3.frac (-692001246407095536055412362245104070663296434114490716800922894349031062324056198581542952809653755466491994530690045357598288046702131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G031082F03AtanDown) = N3.frac (77468021767) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-77468021767) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (77468021767 : Int) * (46716423943105819479389826792878464433336814980801287625905926097544457164205046711979175291934501301111098483238859262110847817761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3619028946900921593013743709869068683307271703375165836905308036018867372846835651934854531166290526332764398584828633977452717113133597203687 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G031082F03AtanDown) * q11EdgeS004G031082F03AtanP6) = N3.frac (3619028946900921593013743709869068683307271703375165836905308036018867372846835651934854531166290526332764398584828633977452717113133597203687) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3619028946900921593013743709869068683307271703375165836905308036018867372846835651934854531166290526332764398584828633977452717113133597203687 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3619028946900921593013743709869068683307271703375165836905308036018867372846835651934854531166290526332764398584828633977452717113133597203687 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G031082F03AtanDown) * q11EdgeS004G031082F03AtanP6) / (13 : Rat)) = N3.frac (3619028946900921593013743709869068683307271703375165836905308036018867372846835651934854531166290526332764398584828633977452717113133597203687) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-692001246407095536055412362245104070663296434114490716800922894349031062324056198581542952809653755466491994530690045357598288046702131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3619028946900921593013743709869068683307271703375165836905308036018867372846835651934854531166290526332764398584828633977452717113133597203687 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanH0) - (((-q11EdgeS004G031082F03AtanDown) * q11EdgeS004G031082F03AtanP6) / (13 : Rat))) = N3.frac (-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-692001246407095536055412362245104070663296434114490716800922894349031062324056198581542952809653755466491994530690045357598288046702131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3619028946900921593013743709869068683307271703375165836905308036018867372846835651934854531166290526332764398584828633977452717113133597203687 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10875516261831545593119030940854044137319550747364371035878999168756461004950356897056574003042206821033554670379594171371528343269208630106476087175176024018273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanH0) + (((-q11EdgeS004G031082F03AtanDown) * q11EdgeS004G031082F03AtanP6) / (13 : Rat))) = N3.frac (-10875516261831545593119030940854044137319550747364371035878999168756461004950356897056574003042206821033554670379594171371528343269208630106476087175176024018273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38734010883 : Int) * 1099511627776 - (-77468021767 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G031082F03AtanUp - q11EdgeS004G031082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10875516261831545593119030940854044137319550747364371035878999168756461004950356897056574003042206821033554670379594171371528343269208630106476087175176024018273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanH0) + (((-q11EdgeS004G031082F03AtanDown) * q11EdgeS004G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F03AtanUp - q11EdgeS004G031082F03AtanDown)) = N3.frac (-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G031082F03AtanSeries.lo = N3.frac (-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e408328103b0199e
  have hBridge53 : q11EdgeS004G031082F03AtanSeries.hi = N3.frac (-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f6e5bbb9f3ea169
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanH0) - (((-q11EdgeS004G031082F03AtanDown) * q11EdgeS004G031082F03AtanP6) / (13 : Rat))) = q11EdgeS004G031082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G031082F03AtanDown * q11EdgeS004G031082F03AtanH0) + (((-q11EdgeS004G031082F03AtanDown) * q11EdgeS004G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F03AtanUp - q11EdgeS004G031082F03AtanDown)) = q11EdgeS004G031082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3beb3388919c41db : q11EdgeS004G031082F03AtanShifted.lo = N3.frac (2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_424f2595ce5241e6 : q11EdgeS004G031082F03AtanShifted.hi = N3.frac (2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanShifted_exact : atanS q11EdgeS004G031082F03AtanReduced = q11EdgeS004G031082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082F03AtanReduced q11EdgeS004G031082F03AtanRatio q11EdgeS004G031082F03AtanIndex q11EdgeS004G031082F03AtanSeries q11EdgeS004G031082F03AtanShifted
    q11EdgeS004G031082F03AtanIndex_exact q11EdgeS004G031082F03AtanRatio_exact q11EdgeS004G031082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082F03AtanSeries.lo = N3.frac (-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e408328103b0199e
  have hBridge9 : q11EdgeS004G031082F03AtanSeries.hi = N3.frac (-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f6e5bbb9f3ea169
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10875516261831570672989632964240683722563460140010346355271903558655710758735046507807467831613274729575455652772941657428810536131642093853805681191004645569183 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G031082F03AtanSeries.lo) = N3.frac (2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10875516261690926429670047070791460090103517571121925432542655543266010279704032027081437660683887632621059674538699767259164581940883176042002546363554183040353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G031082F03AtanSeries.hi) = N3.frac (2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082F03AtanShifted.lo = N3.frac (2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3beb3388919c41db
  have hBridge21 : q11EdgeS004G031082F03AtanShifted.hi = N3.frac (2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_424f2595ce5241e6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G031082F03AtanSeries.lo) = q11EdgeS004G031082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G031082F03AtanSeries.hi) = q11EdgeS004G031082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1b29df2629d65b87 : q11EdgeS004G031082F03AtanPositive.lo = N3.frac (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b25ab94223f6e586 : q11EdgeS004G031082F03AtanPositive.hi = N3.frac (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F03AtanPositive_exact : atanP q11EdgeS004G031082F03AtanMagnitude = q11EdgeS004G031082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082F03AtanMagnitude q11EdgeS004G031082F03AtanReduced q11EdgeS004G031082F03AtanShifted q11EdgeS004G031082F03AtanPositive
    q11EdgeS004G031082F03AtanReduced_exact q11EdgeS004G031082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F03AtanMagnitude = N3.frac (34177468560519815828301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (34177468560519815828301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28147350597869815828300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082F03AtanShifted.lo = N3.frac (2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3beb3388919c41db
  have hBridge24 : q11EdgeS004G031082F03AtanShifted.hi = N3.frac (2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_424f2595ce5241e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2575037392769185000453831014700377858351318941366022584903005746124985834134480751796323462609497478668644828171079089175133815792873385577050295513285736145006574517108316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F03AtanShifted.hi) = N3.frac (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2575037392755772120163913001695139616481268292640222806899203472519195155042341690131261229292548157510974170321973529768986977934922395561821519079636892499017404718793909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F03AtanShifted.lo) = N3.frac (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082F03AtanPositive.lo = N3.frac (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b29df2629d65b87
  have hBridge46 : q11EdgeS004G031082F03AtanPositive.hi = N3.frac (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b25ab94223f6e586
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F03AtanShifted.hi) = q11EdgeS004G031082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F03AtanShifted.lo) = q11EdgeS004G031082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082F03AtanValue_exact : atanI q11EdgeS004G031082F03AtanArgument = q11EdgeS004G031082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082F03AtanArgument q11EdgeS004G031082F03AtanMagnitude q11EdgeS004G031082F03AtanPositive q11EdgeS004G031082F03AtanValue
    q11EdgeS004G031082F03AtanMagnitude_exact q11EdgeS004G031082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F03AtanArgument = N3.frac (34177468560519815828301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (34177468560519815828301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34177468560519815828301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F03AtanPositive.lo = N3.frac (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b29df2629d65b87
  have hBridge10 : q11EdgeS004G031082F03AtanPositive.hi = N3.frac (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b25ab94223f6e586
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1535092151997 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10485462284215182381969164151915584484579652471967971842238240523974831094979643300218900149253101369281302616609431044583822281524241950987636981721652854472957197164899991552 rfl
  have hInt13 : (20586335585691311929519137613165020598578113872565903972984776580547631320050220900812282485090389872818031997826774005235095399666858709830053476465329207998478345215037695377 : Int) * 1099511627776 < ((1535092151997 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4259525709052988671505248837444335896580211624433013501989245443614203590925213232252789981628933906604866452043163295277196850586698802021081370804691337527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G031082F03AtanPositive.lo) = N3.frac (1535092151997) 1099511627776 := root129_rdn_cert (1535092151997 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1535092151999 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10488092212740821359547100521259733978974703709101266945127318959721479893500693358946926302348202935797843620387689265788416733418182741364843057373530867613317128443444330495 rfl
  have hInt17 : (20586335585704724809882780566136599695715536586238503352894378174635426925863497392315289891836863476638061106330289741020673082868072671544587348559532755409511106775983823471 : Int) * 1099511627776 ≤ (1535092151999 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4256895780527349693927312468100186402185160387299718399100167007867554792404163173524763828533832340088325448264905074072602398692758011643875295152813324386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G031082F03AtanPositive.hi) = N3.frac (1535092151999) 1099511627776 := root129_rup_cert (1535092151999 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082F03AtanValue.lo = N3.frac (1535092151997) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G031082F03AtanValue.hi = N3.frac (1535092151999) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1535092151997 : Int) * 1099511627776 = (1535092151997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082F03AtanPositive.lo) = q11EdgeS004G031082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1535092151999 : Int) * 1099511627776 = (1535092151999 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082F03AtanPositive.hi) = q11EdgeS004G031082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082F03 : EV := ⟨⟨((5524843034703 : Rat) / 1099511627776), ((2762421517357 : Rat) / 549755813888)⟩, ⟨((1861101810513 : Rat) / 1099511627776), ((3722203621029 : Rat) / 2199023255552)⟩, ⟨((1535092151997 : Rat) / 1099511627776), ((1535092151999 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G031082F03AtU_exact : edge q11EdgeS004G031082F03U q11EdgeS004G031082Y = q11EdgeS004G031082F03 := by
  refine q11Edge082_exact q11EdgeS004G031082F03U q11EdgeS004G031082Y q11EdgeS004G031082F03LogArgument q11EdgeS004G031082F03AtanArgument q11EdgeS004G031082F03LogValue q11EdgeS004G031082F03AtanValue q11EdgeS004G031082F03
    q11EdgeS004G031082F03LogArgument_exact q11EdgeS004G031082F03AtanArgument_exact q11EdgeS004G031082F03LogValue_exact q11EdgeS004G031082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F03U = N3.frac (34177468560519815828301) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (34177468560519815828301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34177468560519815828301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082F03LogValue.lo = N3.frac (1861101810513) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G031082F03LogValue.hi = N3.frac (3722203621029) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1861101810513 : Int) * (1099511627776 : Int) = (1861101810513 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.lo) = N3.frac (1861101810513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3722203621029 : Int) * (2199023255552 : Int) = (3722203621029 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.hi) = N3.frac (3722203621029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082F03AtanValue.lo = N3.frac (1535092151997) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G031082F03AtanValue.hi = N3.frac (1535092151999) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1861101810513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (761590182737 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.lo) - (1 : Rat)) = N3.frac (761590182737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34177468560519815828301 : Int) * (761590182737 : Int) * (7022349678303062352999869317120000 : Int) = (26029224526494358880385343606239837 : Int) * 6386789826413462245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.lo) - (1 : Rat))) = N3.frac (26029224526494358880385343606239837) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (1535092151997 : Int) * (10972421372348534926562295808 : Int) = (14463729312625240263925078125 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082F03AtanValue.lo) = N3.frac (14463729312625240263925078125) (10972421372348534926562295808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (540180744484850950230759178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((26029224526494358880385343606239837 : Int) * 10972421372348534926562295808 + (14463729312625240263925078125 : Int) * 7022349678303062352999869317120000) * (540180744484850950230759178240000 : Int) = (2714308560505731742253645662018449 : Int) * 7022349678303062352999869317120000 * 10972421372348534926562295808 := rfl
  have hBridge57 : ((q11EdgeS004G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F03AtanValue.lo)) = N3.frac (2714308560505731742253645662018449) (540180744484850950230759178240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3722203621029 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1523180365477 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.hi) - (1 : Rat)) = N3.frac (1523180365477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34177468560519815828301 : Int) * (1523180365477 : Int) * (14044699356606124705999738634240000 : Int) = (52058449053091250166452246659964577 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.hi) - (1 : Rat))) = N3.frac (52058449053091250166452246659964577) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (1535092151999 : Int) * (10972421372348534926562295808 : Int) = (14463729312644084382558359375 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082F03AtanValue.hi) = N3.frac (14463729312644084382558359375) (10972421372348534926562295808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((52058449053091250166452246659964577 : Int) * 10972421372348534926562295808 + (14463729312644084382558359375 : Int) * 14044699356606124705999738634240000) * (14044699356606124705999738634240000 : Int) = (70572022573275678176126946659964577 : Int) * 14044699356606124705999738634240000 * 10972421372348534926562295808 := rfl
  have hBridge77 : ((q11EdgeS004G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F03AtanValue.hi)) = N3.frac (70572022573275678176126946659964577) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (540180744484850950230759178240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5524843034703 : Int) * 540180744484850950230759178240000 ≤ (2714308560505731742253645662018449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178739419757664073173915270119424 rfl
  have hInt80 : (2714308560505731742253645662018449 : Int) * 1099511627776 < ((5524843034703 : Int)+1) * 540180744484850950230759178240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361441324727186877056843908120575 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F03AtanValue.lo))) = N3.frac (5524843034703) 1099511627776 := root129_rdn_cert (5524843034703 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14044699356606124705999738634240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5524843034714 : Int)-1) * 14044699356606124705999738634240000 < (70572022573275678176126946659964577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3456542885537030735026897396170751 rfl
  have hInt84 : (70572022573275678176126946659964577 : Int) * 1099511627776 ≤ (5524843034714 : Int) * 14044699356606124705999738634240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10588156471069093970972841238069248 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F03AtanValue.hi))) = N3.frac (5524843034714) 1099511627776 := root129_rup_cert (5524843034714 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082F03.g.lo = N3.frac (5524843034703) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5524843034703 : Int) * 1099511627776 = (5524843034703 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F03AtanValue.lo))) = q11EdgeS004G031082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082F03.g.hi = N3.frac (2762421517357) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5524843034714 : Int) * 549755813888 = (2762421517357 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F03AtanValue.hi))) = q11EdgeS004G031082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082F03.l.lo = N3.frac (1861101810513) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1861101810513 : Int) * 1099511627776 = (1861101810513 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.lo) = q11EdgeS004G031082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082F03.l.hi = N3.frac (3722203621029) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3722203621029 : Int) * 2199023255552 = (3722203621029 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F03LogValue.hi) = q11EdgeS004G031082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082F03.a.lo = N3.frac (1535092151997) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1535092151997 : Int) * 1099511627776 = (1535092151997 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G031082F03AtanValue.lo = q11EdgeS004G031082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082F03.a.hi = N3.frac (1535092151999) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1535092151999 : Int) * 1099511627776 = (1535092151999 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G031082F03AtanValue.hi = q11EdgeS004G031082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082F03_exact : edge (q11EdgeS004G031082X + frequencyEdge 3) q11EdgeS004G031082Y = q11EdgeS004G031082F03 := by
  rw [q11EdgeS004G031082F03U_exact]
  exact q11EdgeS004G031082F03AtU_exact

end Li2Lean.P0.Q11Data
end
