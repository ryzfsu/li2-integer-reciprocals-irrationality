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
def q11EdgeS004G031082E2U : Rat := ((-949875484754226519199 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082E2LogArgument : Rat := ((37264586080011263611530928476895039515601601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082E2AtanArgument : Rat := ((-949875484754226519199 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082E2U_exact : q11EdgeS004G031082X - 2 = q11EdgeS004G031082E2U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 1 - (2 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (-949875484754226519199 : Int) * 6386789826413462245000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082X - (2 : Rat)) = N3.frac (-949875484754226519199) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082E2U = N3.frac (-949875484754226519199) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-949875484754226519199 : Int) * 6386789826413462245000 = (-949875484754226519199 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X - (2 : Rat)) = q11EdgeS004G031082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082E2LogArgument_exact : q11EdgeS004G031082E2U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082E2LogArgument := by
  have hBridge1 : q11EdgeS004G031082E2U = N3.frac (-949875484754226519199) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-949875484754226519199 : Int) * (-949875484754226519199 : Int) * (40791084286778503195773189768040440025000000 : Int) = (902263436537076816508428476895039515601601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082E2U * q11EdgeS004G031082E2U) = N3.frac (902263436537076816508428476895039515601601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2U ^ 2) = (q11EdgeS004G031082E2U * q11EdgeS004G031082E2U) := pow_two q11EdgeS004G031082E2U
  have hBridge8 : (q11EdgeS004G031082E2U ^ 2) = N3.frac (902263436537076816508428476895039515601601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((902263436537076816508428476895039515601601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (37264586080011263611530928476895039515601601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082E2U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082E2LogArgument = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37264586080011263611530928476895039515601601 : Int) * 40791084286778503195773189768040440025000000 = (37264586080011263611530928476895039515601601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082E2U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082E2AtanArgument_exact : q11EdgeS004G031082E2U / q11EdgeS004G031082Y = q11EdgeS004G031082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G031082E2U = N3.frac (-949875484754226519199) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-949875484754226519199 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (-949875484754226519199 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082E2U / q11EdgeS004G031082Y) = N3.frac (-949875484754226519199) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082E2AtanArgument = N3.frac (-949875484754226519199) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-949875484754226519199 : Int) * 6030117962650000000000 = (-949875484754226519199 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082E2U / q11EdgeS004G031082Y) = q11EdgeS004G031082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082E2LogK : Int := 0
def q11EdgeS004G031082E2LogDown : Rat := ((1004455910295 : Rat) / 1099511627776)
def q11EdgeS004G031082E2LogUp : Rat := ((125556988787 : Rat) / 137438953472)
def q11EdgeS004G031082E2LogY : Rat := ((-95055717481 : Rat) / 2103967538071)
theorem q11EdgeS004G031082E2LogK_exact : logRed q11EdgeS004G031082E2LogArgument = q11EdgeS004G031082E2LogK := by
  have hBridge1 : q11EdgeS004G031082E2LogArgument = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15890546316196006802701383665968626189041599 : Int) * 37264586080011263611530928476895039515601601 + (14516766136815474544222030426576073666927124 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082E2LogArgument.num = (37264586080011263611530928476895039515601601 : Int) ∧ q11EdgeS004G031082E2LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (-15890546316196006802701383665968626189041599) (14516766136815474544222030426576073666927124) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37264586080011263611530928476895039515601601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37264586080011263611530928476895039515601601 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37264586080011263611530928476895039515601601 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 40791084286778503195773189768040440025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40791084286778503195773189768040440025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40791084286778503195773189768040440025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37264586080011263611530928476895039515601601 : Int) * 1 * (40791084286778503195773189768040440025000000 : Int) = (37264586080011263611530928476895039515601601 : Int) * 40791084286778503195773189768040440025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082E2LogArgument / pow2z (0 : Int)) = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (37264586080011263611530928476895039515601601 : Int) * 3 ≤ (4 : Int) * 40791084286778503195773189768040440025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51370578907080221948499973641476641553195197 rfl
  have hBridge42 : (q11EdgeS004G031082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt45 : (2 : Int) * 40791084286778503195773189768040440025000000 ≤ (37264586080011263611530928476895039515601601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30211589666476784443046405894604238496804803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G031082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37264586080011263611530928476895039515601601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G031082E2LogDown_exact : rdn (q11EdgeS004G031082E2LogArgument / pow2z q11EdgeS004G031082E2LogK) = q11EdgeS004G031082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G031082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G031082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogArgument = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37264586080011263611530928476895039515601601 : Int) * 1 * (40791084286778503195773189768040440025000000 : Int) = (37264586080011263611530928476895039515601601 : Int) * 40791084286778503195773189768040440025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E2LogArgument / pow2z q11EdgeS004G031082E2LogK) = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40791084286778503195773189768040440025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1004455910295 : Int) * 40791084286778503195773189768040440025000000 ≤ (37264586080011263611530928476895039515601601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35883169381081768186657220415231306046669376 rfl
  have hInt18 : (37264586080011263611530928476895039515601601 : Int) * 1099511627776 < ((1004455910295 : Int)+1) * 40791084286778503195773189768040440025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4907914905696735009115969352809133978330623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082E2LogArgument / pow2z q11EdgeS004G031082E2LogK)) = N3.frac (1004455910295) 1099511627776 := root129_rdn_cert (1004455910295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082E2LogDown = N3.frac (1004455910295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1004455910295 : Int) * 1099511627776 = (1004455910295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082E2LogArgument / pow2z q11EdgeS004G031082E2LogK)) = q11EdgeS004G031082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082E2LogUp_exact : rup (q11EdgeS004G031082E2LogArgument / pow2z q11EdgeS004G031082E2LogK) = q11EdgeS004G031082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G031082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G031082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogArgument = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37264586080011263611530928476895039515601601 : Int) * 1 * (40791084286778503195773189768040440025000000 : Int) = (37264586080011263611530928476895039515601601 : Int) * 40791084286778503195773189768040440025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E2LogArgument / pow2z q11EdgeS004G031082E2LogK) = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40791084286778503195773189768040440025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1004455910296 : Int)-1) * 40791084286778503195773189768040440025000000 < (37264586080011263611530928476895039515601601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35883169381081768186657220415231306046669375 rfl
  have hInt18 : (37264586080011263611530928476895039515601601 : Int) * 1099511627776 ≤ (1004455910296 : Int) * 40791084286778503195773189768040440025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4907914905696735009115969352809133978330624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082E2LogArgument / pow2z q11EdgeS004G031082E2LogK)) = N3.frac (1004455910296) 1099511627776 := root129_rup_cert (1004455910296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082E2LogUp = N3.frac (125556988787) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1004455910296 : Int) * 137438953472 = (125556988787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082E2LogArgument / pow2z q11EdgeS004G031082E2LogK)) = q11EdgeS004G031082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082E2LogY_exact : logCoordinate q11EdgeS004G031082E2LogDown = q11EdgeS004G031082E2LogY := by
  have hBridge1 : q11EdgeS004G031082E2LogDown = N3.frac (1004455910295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1004455910295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-95055717481 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082E2LogDown - (1 : Rat)) = N3.frac (-95055717481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1004455910295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2103967538071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082E2LogDown + (1 : Rat)) = N3.frac (2103967538071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-95055717481 : Int) * 1099511627776 * (2103967538071 : Int) = (-95055717481 : Int) * 1099511627776 * (2103967538071 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082E2LogDown - (1 : Rat)) / (q11EdgeS004G031082E2LogDown + (1 : Rat))) = N3.frac (-95055717481) (2103967538071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082E2LogDown = ((q11EdgeS004G031082E2LogDown - (1 : Rat)) / (q11EdgeS004G031082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082E2LogDown = N3.frac (-95055717481) (2103967538071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt23 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-95055717481 : Int) * 2103967538071 = (-95055717481 : Int) * 2103967538071 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082E2LogDown = q11EdgeS004G031082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082E2LogH0 : Rat := ((841959687308611190513748100121049554426816999782894354027890117208130801339240832258338095204302667833327240850251271391218804 : Rat) / 841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495)
def q11EdgeS004G031082E2LogH1 : Rat := ((63434942956265970110869032340891557724606908472775404366765140868804223409001991096015850949929390469 : Rat) / 190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695)
def q11EdgeS004G031082E2LogH2 : Rat := ((8600092826621790288498551275465050779429119086179156650833529438588564648864 : Rat) / 42937762353295475976891656987184481517944677986721002153898638464986619400895)
def q11EdgeS004G031082E2LogH3 : Rat := ((277576932100284232951883175917905855956596876826617 : Rat) / 1939953561629391224612972494749703215420816966484419)
def q11EdgeS004G031082E2LogH4 : Rat := ((48774793718654442379279700 : Rat) / 438241260724397938605703059)
def q11EdgeS004G031082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082E2LogP1 : Rat := ((9035589425827688985361 : Rat) / 4426679401256544834401041)
def q11EdgeS004G031082E2LogP2 : Rat := ((81641876272129146312318731871337921672300321 : Rat) / 19595490521509002268817903987370739549705221883681)
def q11EdgeS004G031082E2LogP3 : Rat := ((737682473949182618388511755160469591661536993038214170027364600881 : Rat) / 86742954249081769650286175731685821248373086841860610411916441343407311921)
def q11EdgeS004G031082E2LogP4 : Rat := ((6665395961233644112486638632505412775978642165601018115481973955429071427533003616703041 : Rat) / 383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761)
def q11EdgeS004G031082E2LogP5 : Rat := ((60225781266277299517180564666983006214300382831253906781335151070552194476841377284825938227791108357333182801 : Rat) / 1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201)
def q11EdgeS004G031082E2LogP6 : Rat := ((544175432371786492423852895723562574361286034154073201197442088977069405807960354769737248193751953695804112686846188921376425976161 : Rat) / 7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241)
theorem q11EdgeS004G031082E2LogH6_exact : hsum (q11EdgeS004G031082E2LogY ^ 2) 6 0 = q11EdgeS004G031082E2LogH6 := by
  have hBridge1 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt2 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge6 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge8 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082E2LogH5_exact : hsum (q11EdgeS004G031082E2LogY ^ 2) 5 1 = q11EdgeS004G031082E2LogH5 := by
  have hBridge1 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt2 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge6 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge8 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9035589425827688985361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4426679401256544834401041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH6)) = q11EdgeS004G031082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 5 0 q11EdgeS004G031082E2LogH6 q11EdgeS004G031082E2LogH5 q11EdgeS004G031082E2LogH6_exact hBridge32
theorem q11EdgeS004G031082E2LogH4_exact : hsum (q11EdgeS004G031082E2LogY ^ 2) 4 2 = q11EdgeS004G031082E2LogH4 := by
  have hBridge1 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt2 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge6 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge8 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogH4 = N3.frac (48774793718654442379279700) (438241260724397938605703059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48693473413821993178411451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9035589425827688985361 : Int) * (1 : Int) * (48693473413821993178411451 : Int) = (9035589425827688985361 : Int) * 4426679401256544834401041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH5) = N3.frac (9035589425827688985361) (48693473413821993178411451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48693473413821993178411451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (438241260724397938605703059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48693473413821993178411451 + (9035589425827688985361 : Int) * 9) * (438241260724397938605703059 : Int) = (48774793718654442379279700 : Int) * 9 * 48693473413821993178411451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH5)) = N3.frac (48774793718654442379279700) (438241260724397938605703059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438241260724397938605703059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438241260724397938605703059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48774793718654442379279700 : Int) * 438241260724397938605703059 = (48774793718654442379279700 : Int) * 438241260724397938605703059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH5)) = q11EdgeS004G031082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 4 1 q11EdgeS004G031082E2LogH5 q11EdgeS004G031082E2LogH4 q11EdgeS004G031082E2LogH5_exact hBridge32
theorem q11EdgeS004G031082E2LogH3_exact : hsum (q11EdgeS004G031082E2LogY ^ 2) 3 3 = q11EdgeS004G031082E2LogH3 := by
  have hBridge1 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt2 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge6 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge8 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogH3 = N3.frac (277576932100284232951883175917905855956596876826617) (1939953561629391224612972494749703215420816966484419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E2LogH4 = N3.frac (48774793718654442379279700) (438241260724397938605703059) := rfl
  have hInt19 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (438241260724397938605703059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1939953561629391224612972494749703215420816966484419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9035589425827688985361 : Int) * (48774793718654442379279700 : Int) * (1939953561629391224612972494749703215420816966484419 : Int) = (440709010371200864315676667948253753623024471700 : Int) * 4426679401256544834401041 * 438241260724397938605703059 := rfl
  have hBridge23 : ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH4) = N3.frac (440709010371200864315676667948253753623024471700) (1939953561629391224612972494749703215420816966484419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1939953561629391224612972494749703215420816966484419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1939953561629391224612972494749703215420816966484419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1939953561629391224612972494749703215420816966484419 + (440709010371200864315676667948253753623024471700 : Int) * 7) * (1939953561629391224612972494749703215420816966484419 : Int) = (277576932100284232951883175917905855956596876826617 : Int) * 7 * 1939953561629391224612972494749703215420816966484419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH4)) = N3.frac (277576932100284232951883175917905855956596876826617) (1939953561629391224612972494749703215420816966484419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1939953561629391224612972494749703215420816966484419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1939953561629391224612972494749703215420816966484419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277576932100284232951883175917905855956596876826617 : Int) * 1939953561629391224612972494749703215420816966484419 = (277576932100284232951883175917905855956596876826617 : Int) * 1939953561629391224612972494749703215420816966484419 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH4)) = q11EdgeS004G031082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 3 2 q11EdgeS004G031082E2LogH4 q11EdgeS004G031082E2LogH3 q11EdgeS004G031082E2LogH4_exact hBridge32
theorem q11EdgeS004G031082E2LogH2_exact : hsum (q11EdgeS004G031082E2LogY ^ 2) 2 4 = q11EdgeS004G031082E2LogH2 := by
  have hBridge1 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt2 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge6 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge8 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogH2 = N3.frac (8600092826621790288498551275465050779429119086179156650833529438588564648864) (42937762353295475976891656987184481517944677986721002153898638464986619400895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E2LogH3 = N3.frac (277576932100284232951883175917905855956596876826617) (1939953561629391224612972494749703215420816966484419) := rfl
  have hInt19 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1939953561629391224612972494749703215420816966484419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8587552470659095195378331397436896303588935597344200430779727692997323880179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9035589425827688985361 : Int) * (277576932100284232951883175917905855956596876826617 : Int) * (8587552470659095195378331397436896303588935597344200430779727692997323880179 : Int) = (2508071192539018624043975605630895168036697766991244010760349118248153737 : Int) * 4426679401256544834401041 * 1939953561629391224612972494749703215420816966484419 := rfl
  have hBridge23 : ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH3) = N3.frac (2508071192539018624043975605630895168036697766991244010760349118248153737) (8587552470659095195378331397436896303588935597344200430779727692997323880179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8587552470659095195378331397436896303588935597344200430779727692997323880179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42937762353295475976891656987184481517944677986721002153898638464986619400895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8587552470659095195378331397436896303588935597344200430779727692997323880179 + (2508071192539018624043975605630895168036697766991244010760349118248153737 : Int) * 5) * (42937762353295475976891656987184481517944677986721002153898638464986619400895 : Int) = (8600092826621790288498551275465050779429119086179156650833529438588564648864 : Int) * 5 * 8587552470659095195378331397436896303588935597344200430779727692997323880179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH3)) = N3.frac (8600092826621790288498551275465050779429119086179156650833529438588564648864) (42937762353295475976891656987184481517944677986721002153898638464986619400895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42937762353295475976891656987184481517944677986721002153898638464986619400895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42937762353295475976891656987184481517944677986721002153898638464986619400895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8600092826621790288498551275465050779429119086179156650833529438588564648864 : Int) * 42937762353295475976891656987184481517944677986721002153898638464986619400895 = (8600092826621790288498551275465050779429119086179156650833529438588564648864 : Int) * 42937762353295475976891656987184481517944677986721002153898638464986619400895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH3)) = q11EdgeS004G031082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 2 3 q11EdgeS004G031082E2LogH3 q11EdgeS004G031082E2LogH2 q11EdgeS004G031082E2LogH3_exact hBridge32
theorem q11EdgeS004G031082E2LogH1_exact : hsum (q11EdgeS004G031082E2LogY ^ 2) 1 5 = q11EdgeS004G031082E2LogH1 := by
  have hBridge1 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt2 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge6 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge8 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogH1 = N3.frac (63434942956265970110869032340891557724606908472775404366765140868804223409001991096015850949929390469) (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E2LogH2 = N3.frac (8600092826621790288498551275465050779429119086179156650833529438588564648864) (42937762353295475976891656987184481517944677986721002153898638464986619400895) := rfl
  have hInt19 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42937762353295475976891656987184481517944677986721002153898638464986619400895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9035589425827688985361 : Int) * (8600092826621790288498551275465050779429119086179156650833529438588564648864 : Int) * (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 : Int) = (77706907805360408911002213125592964153005856245188081276947521717332100603148289697355597401279904 : Int) * 4426679401256544834401041 * 42937762353295475976891656987184481517944677986721002153898638464986619400895 := rfl
  have hBridge23 : ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH2) = N3.frac (77706907805360408911002213125592964153005856245188081276947521717332100603148289697355597401279904) (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 + (77706907805360408911002213125592964153005856245188081276947521717332100603148289697355597401279904 : Int) * 3) * (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 : Int) = (63434942956265970110869032340891557724606908472775404366765140868804223409001991096015850949929390469 : Int) * 3 * 190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH2)) = N3.frac (63434942956265970110869032340891557724606908472775404366765140868804223409001991096015850949929390469) (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63434942956265970110869032340891557724606908472775404366765140868804223409001991096015850949929390469 : Int) * 190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 = (63434942956265970110869032340891557724606908472775404366765140868804223409001991096015850949929390469 : Int) * 190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH2)) = q11EdgeS004G031082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 1 4 q11EdgeS004G031082E2LogH2 q11EdgeS004G031082E2LogH1 q11EdgeS004G031082E2LogH2_exact hBridge32
theorem q11EdgeS004G031082E2LogH0_exact : hsum (q11EdgeS004G031082E2LogY ^ 2) 0 6 = q11EdgeS004G031082E2LogH0 := by
  have hBridge1 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt2 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge6 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge8 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E2LogH0 = N3.frac (841959687308611190513748100121049554426816999782894354027890117208130801339240832258338095204302667833327240850251271391218804) (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E2LogH1 = N3.frac (63434942956265970110869032340891557724606908472775404366765140868804223409001991096015850949929390469) (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695) := rfl
  have hInt19 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9035589425827688985361 : Int) * (63434942956265970110869032340891557724606908472775404366765140868804223409001991096015850949929390469 : Int) * (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 : Int) = (573172099803619440593039000777660296104423672561762998032844396824767081585200642241853404999448321020712255536879793924309 : Int) * 4426679401256544834401041 * 190071708145381829105874090383297894281361707849590648856464580041260673925196528418955486057584331695 := rfl
  have hBridge23 : ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH1) = N3.frac (573172099803619440593039000777660296104423672561762998032844396824767081585200642241853404999448321020712255536879793924309) (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 + (573172099803619440593039000777660296104423672561762998032844396824767081585200642241853404999448321020712255536879793924309 : Int) * 1) * (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 : Int) = (841959687308611190513748100121049554426816999782894354027890117208130801339240832258338095204302667833327240850251271391218804 : Int) * 1 * 841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH1)) = N3.frac (841959687308611190513748100121049554426816999782894354027890117208130801339240832258338095204302667833327240850251271391218804) (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (841959687308611190513748100121049554426816999782894354027890117208130801339240832258338095204302667833327240850251271391218804 : Int) * 841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 = (841959687308611190513748100121049554426816999782894354027890117208130801339240832258338095204302667833327240850251271391218804 : Int) * 841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082E2LogY ^ 2) * q11EdgeS004G031082E2LogH1)) = q11EdgeS004G031082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 0 5 q11EdgeS004G031082E2LogH1 q11EdgeS004G031082E2LogH0 q11EdgeS004G031082E2LogH1_exact hBridge32
theorem q11EdgeS004G031082E2LogP0_exact : (q11EdgeS004G031082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082E2LogP0 := by
  have hBridge1 : q11EdgeS004G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082E2LogP1_exact : (q11EdgeS004G031082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082E2LogP1 := by
  have hBridge1 : q11EdgeS004G031082E2LogP1 = N3.frac (9035589425827688985361) (4426679401256544834401041) := rfl
  have hBridge2 : q11EdgeS004G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt4 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge8 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge10 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9035589425827688985361 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 1 * 4426679401256544834401041 := rfl
  have hBridge15 : (q11EdgeS004G031082E2LogP0 * (q11EdgeS004G031082E2LogY ^ 2)) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9035589425827688985361 : Int) * 4426679401256544834401041 = (9035589425827688985361 : Int) * 4426679401256544834401041 := rfl
  have hBridge19 : (q11EdgeS004G031082E2LogP0 * (q11EdgeS004G031082E2LogY ^ 2)) = q11EdgeS004G031082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 0 q11EdgeS004G031082E2LogP0 q11EdgeS004G031082E2LogP1 q11EdgeS004G031082E2LogP0_exact hBridge19
theorem q11EdgeS004G031082E2LogP2_exact : (q11EdgeS004G031082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082E2LogP2 := by
  have hBridge1 : q11EdgeS004G031082E2LogP2 = N3.frac (81641876272129146312318731871337921672300321) (19595490521509002268817903987370739549705221883681) := rfl
  have hBridge2 : q11EdgeS004G031082E2LogP1 = N3.frac (9035589425827688985361) (4426679401256544834401041) := rfl
  have hBridge3 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt4 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge8 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge10 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge9.trans hBridge8
  have hInt11 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19595490521509002268817903987370739549705221883681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9035589425827688985361 : Int) * (9035589425827688985361 : Int) * (19595490521509002268817903987370739549705221883681 : Int) = (81641876272129146312318731871337921672300321 : Int) * 4426679401256544834401041 * 4426679401256544834401041 := rfl
  have hBridge15 : (q11EdgeS004G031082E2LogP1 * (q11EdgeS004G031082E2LogY ^ 2)) = N3.frac (81641876272129146312318731871337921672300321) (19595490521509002268817903987370739549705221883681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19595490521509002268817903987370739549705221883681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19595490521509002268817903987370739549705221883681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81641876272129146312318731871337921672300321 : Int) * 19595490521509002268817903987370739549705221883681 = (81641876272129146312318731871337921672300321 : Int) * 19595490521509002268817903987370739549705221883681 := rfl
  have hBridge19 : (q11EdgeS004G031082E2LogP1 * (q11EdgeS004G031082E2LogY ^ 2)) = q11EdgeS004G031082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 1 q11EdgeS004G031082E2LogP1 q11EdgeS004G031082E2LogP2 q11EdgeS004G031082E2LogP1_exact hBridge19
theorem q11EdgeS004G031082E2LogP3_exact : (q11EdgeS004G031082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082E2LogP3 := by
  have hBridge1 : q11EdgeS004G031082E2LogP3 = N3.frac (737682473949182618388511755160469591661536993038214170027364600881) (86742954249081769650286175731685821248373086841860610411916441343407311921) := rfl
  have hBridge2 : q11EdgeS004G031082E2LogP2 = N3.frac (81641876272129146312318731871337921672300321) (19595490521509002268817903987370739549705221883681) := rfl
  have hBridge3 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt4 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge8 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge10 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge9.trans hBridge8
  have hInt11 : (19595490521509002268817903987370739549705221883681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86742954249081769650286175731685821248373086841860610411916441343407311921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81641876272129146312318731871337921672300321 : Int) * (9035589425827688985361 : Int) * (86742954249081769650286175731685821248373086841860610411916441343407311921 : Int) = (737682473949182618388511755160469591661536993038214170027364600881 : Int) * 19595490521509002268817903987370739549705221883681 * 4426679401256544834401041 := rfl
  have hBridge15 : (q11EdgeS004G031082E2LogP2 * (q11EdgeS004G031082E2LogY ^ 2)) = N3.frac (737682473949182618388511755160469591661536993038214170027364600881) (86742954249081769650286175731685821248373086841860610411916441343407311921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86742954249081769650286175731685821248373086841860610411916441343407311921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86742954249081769650286175731685821248373086841860610411916441343407311921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (737682473949182618388511755160469591661536993038214170027364600881 : Int) * 86742954249081769650286175731685821248373086841860610411916441343407311921 = (737682473949182618388511755160469591661536993038214170027364600881 : Int) * 86742954249081769650286175731685821248373086841860610411916441343407311921 := rfl
  have hBridge19 : (q11EdgeS004G031082E2LogP2 * (q11EdgeS004G031082E2LogY ^ 2)) = q11EdgeS004G031082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 2 q11EdgeS004G031082E2LogP2 q11EdgeS004G031082E2LogP3 q11EdgeS004G031082E2LogP2_exact hBridge19
theorem q11EdgeS004G031082E2LogP4_exact : (q11EdgeS004G031082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082E2LogP4 := by
  have hBridge1 : q11EdgeS004G031082E2LogP4 = N3.frac (6665395961233644112486638632505412775978642165601018115481973955429071427533003616703041) (383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761) := rfl
  have hBridge2 : q11EdgeS004G031082E2LogP3 = N3.frac (737682473949182618388511755160469591661536993038214170027364600881) (86742954249081769650286175731685821248373086841860610411916441343407311921) := rfl
  have hBridge3 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt4 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge8 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge10 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge9.trans hBridge8
  have hInt11 : (86742954249081769650286175731685821248373086841860610411916441343407311921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (737682473949182618388511755160469591661536993038214170027364600881 : Int) * (9035589425827688985361 : Int) * (383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761 : Int) = (6665395961233644112486638632505412775978642165601018115481973955429071427533003616703041 : Int) * 86742954249081769650286175731685821248373086841860610411916441343407311921 * 4426679401256544834401041 := rfl
  have hBridge15 : (q11EdgeS004G031082E2LogP3 * (q11EdgeS004G031082E2LogY ^ 2)) = N3.frac (6665395961233644112486638632505412775978642165601018115481973955429071427533003616703041) (383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6665395961233644112486638632505412775978642165601018115481973955429071427533003616703041 : Int) * 383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761 = (6665395961233644112486638632505412775978642165601018115481973955429071427533003616703041 : Int) * 383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761 := rfl
  have hBridge19 : (q11EdgeS004G031082E2LogP3 * (q11EdgeS004G031082E2LogY ^ 2)) = q11EdgeS004G031082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 3 q11EdgeS004G031082E2LogP3 q11EdgeS004G031082E2LogP4 q11EdgeS004G031082E2LogP3_exact hBridge19
theorem q11EdgeS004G031082E2LogP5_exact : (q11EdgeS004G031082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082E2LogP5 := by
  have hBridge1 : q11EdgeS004G031082E2LogP5 = N3.frac (60225781266277299517180564666983006214300382831253906781335151070552194476841377284825938227791108357333182801) (1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201) := rfl
  have hBridge2 : q11EdgeS004G031082E2LogP4 = N3.frac (6665395961233644112486638632505412775978642165601018115481973955429071427533003616703041) (383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761) := rfl
  have hBridge3 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt4 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge8 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge10 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge9.trans hBridge8
  have hInt11 : (383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6665395961233644112486638632505412775978642165601018115481973955429071427533003616703041 : Int) * (9035589425827688985361 : Int) * (1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201 : Int) = (60225781266277299517180564666983006214300382831253906781335151070552194476841377284825938227791108357333182801 : Int) * 383983248778549149708836546228884634911841834039577068396898141497496310959992986704960577894109761 * 4426679401256544834401041 := rfl
  have hBridge15 : (q11EdgeS004G031082E2LogP4 * (q11EdgeS004G031082E2LogY ^ 2)) = N3.frac (60225781266277299517180564666983006214300382831253906781335151070552194476841377284825938227791108357333182801) (1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60225781266277299517180564666983006214300382831253906781335151070552194476841377284825938227791108357333182801 : Int) * 1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201 = (60225781266277299517180564666983006214300382831253906781335151070552194476841377284825938227791108357333182801 : Int) * 1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201 := rfl
  have hBridge19 : (q11EdgeS004G031082E2LogP4 * (q11EdgeS004G031082E2LogY ^ 2)) = q11EdgeS004G031082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 4 q11EdgeS004G031082E2LogP4 q11EdgeS004G031082E2LogP5 q11EdgeS004G031082E2LogP4_exact hBridge19
theorem q11EdgeS004G031082E2LogP6_exact : (q11EdgeS004G031082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082E2LogP6 := by
  have hBridge1 : q11EdgeS004G031082E2LogP6 = N3.frac (544175432371786492423852895723562574361286034154073201197442088977069405807960354769737248193751953695804112686846188921376425976161) (7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241) := rfl
  have hBridge2 : q11EdgeS004G031082E2LogP5 = N3.frac (60225781266277299517180564666983006214300382831253906781335151070552194476841377284825938227791108357333182801) (1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201) := rfl
  have hBridge3 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hInt4 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge8 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge10 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge9.trans hBridge8
  have hInt11 : (1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60225781266277299517180564666983006214300382831253906781335151070552194476841377284825938227791108357333182801 : Int) * (9035589425827688985361 : Int) * (7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241 : Int) = (544175432371786492423852895723562574361286034154073201197442088977069405807960354769737248193751953695804112686846188921376425976161 : Int) * 1699770737795570850652838507313680594203459749717843618242135904669305119712435619426457054140006504065265714332756346661201 * 4426679401256544834401041 := rfl
  have hBridge15 : (q11EdgeS004G031082E2LogP5 * (q11EdgeS004G031082E2LogY ^ 2)) = N3.frac (544175432371786492423852895723562574361286034154073201197442088977069405807960354769737248193751953695804112686846188921376425976161) (7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (544175432371786492423852895723562574361286034154073201197442088977069405807960354769737248193751953695804112686846188921376425976161 : Int) * 7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241 = (544175432371786492423852895723562574361286034154073201197442088977069405807960354769737248193751953695804112686846188921376425976161 : Int) * 7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241 := rfl
  have hBridge19 : (q11EdgeS004G031082E2LogP5 * (q11EdgeS004G031082E2LogY ^ 2)) = q11EdgeS004G031082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2LogY ^ 2) 5 q11EdgeS004G031082E2LogP5 q11EdgeS004G031082E2LogP6 q11EdgeS004G031082E2LogP5_exact hBridge19
def q11EdgeS004G031082E2LogPositive : QI := ⟨((-99417945123 : Rat) / 1099511627776), ((-99417945121 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082E2LogPositive_exact : logPos q11EdgeS004G031082E2LogArgument q11EdgeS004G031082E2LogK = q11EdgeS004G031082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082E2LogArgument q11EdgeS004G031082E2LogK q11EdgeS004G031082E2LogDown q11EdgeS004G031082E2LogUp q11EdgeS004G031082E2LogY q11EdgeS004G031082E2LogH0 q11EdgeS004G031082E2LogP6 q11EdgeS004G031082E2LogPositive
    q11EdgeS004G031082E2LogDown_exact q11EdgeS004G031082E2LogUp_exact q11EdgeS004G031082E2LogY_exact q11EdgeS004G031082E2LogH0_exact q11EdgeS004G031082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E2LogDown = N3.frac (1004455910295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082E2LogUp = N3.frac (125556988787) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G031082E2LogY = N3.frac (-95055717481) (2103967538071) := rfl
  have hBridge7 : q11EdgeS004G031082E2LogH0 = N3.frac (841959687308611190513748100121049554426816999782894354027890117208130801339240832258338095204302667833327240850251271391218804) (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495) := rfl
  have hBridge8 : q11EdgeS004G031082E2LogP6 = N3.frac (544175432371786492423852895723562574361286034154073201197442088977069405807960354769737248193751953695804112686846188921376425976161) (7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1004455910295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004455910294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2103967538071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103967538070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-95055717481 : Int) * 1 < (0 : Int) * 2103967538071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95055717480 rfl
  have hBridge16 : q11EdgeS004G031082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082E2LogY) = N3.frac (95055717481) (2103967538071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-95055717481) (2103967538071))
  have hInt18 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-95055717481 : Int) * (841959687308611190513748100121049554426816999782894354027890117208130801339240832258338095204302667833327240850251271391218804 : Int) * (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 : Int) = (-80033082167198446583949906651506988346796449621450844052945117375848057928197012990167897184319875369179340602482727081224752457278712724 : Int) * 2103967538071 * 841386515208807571073155061120271894130712576110332591029857272811306034257655631616096241799303219512306528594714391597294495 := rfl
  have hBridge22 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0) = N3.frac (-80033082167198446583949906651506988346796449621450844052945117375848057928197012990167897184319875369179340602482727081224752457278712724) (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-80033082167198446583949906651506988346796449621450844052945117375848057928197012990167897184319875369179340602482727081224752457278712724 : Int) * (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 : Int) = (-160066164334396893167899813303013976693592899242901688105890234751696115856394025980335794368639750738358681204965454162449504914557425448 : Int) * 1 * 1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) = N3.frac (-160066164334396893167899813303013976693592899242901688105890234751696115856394025980335794368639750738358681204965454162449504914557425448) (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15830967340755365551921457841912140309382739155081780815040950213965862634174001518151258894593085529357629740712010996437069415982922799495311468278848355085111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95055717481 : Int) * (544175432371786492423852895723562574361286034154073201197442088977069405807960354769737248193751953695804112686846188921376425976161 : Int) * (15830967340755365551921457841912140309382739155081780815040950213965862634174001518151258894593085529357629740712010996437069415982922799495311468278848355085111 : Int) = (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441 : Int) * 2103967538071 * 7524340111858293036068467628777302507858156258789127629908766278808594540387148932230232594208751054964617242022069245563380217678968202806988710241 := rfl
  have hBridge32 : ((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) = N3.frac (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441) (15830967340755365551921457841912140309382739155081780815040950213965862634174001518151258894593085529357629740712010996437069415982922799495311468278848355085111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2103967538071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-95055717481 : Int) * (-95055717481 : Int) * (4426679401256544834401041 : Int) = (9035589425827688985361 : Int) * 2103967538071 * 2103967538071 := rfl
  have hBridge37 : (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) = N3.frac (9035589425827688985361) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082E2LogY ^ 2) = (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogY) := pow_two q11EdgeS004G031082E2LogY
  have hBridge39 : (q11EdgeS004G031082E2LogY ^ 2) = N3.frac (9035589425827688985361) (4426679401256544834401041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4426679401256544834401041 - (9035589425827688985361 : Int) * 1) * (4426679401256544834401041 : Int) = (4417643811830717145415680 : Int) * 1 * 4426679401256544834401041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2)) = N3.frac (4417643811830717145415680) (4426679401256544834401041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15830967340755365551921457841912140309382739155081780815040950213965862634174001518151258894593085529357629740712010996437069415982922799495311468278848355085111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4426679401256544834401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15798653701537637443274428061657121551593277688872307140689967097128849317758891842593352911461537414075298970682111185213597824316626930507871206586725989089280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4417643811830717145415680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441 : Int) * 4426679401256544834401041 * (15798653701537637443274428061657121551593277688872307140689967097128849317758891842593352911461537414075298970682111185213597824316626930507871206586725989089280 : Int) = (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441 : Int) * 15830967340755365551921457841912140309382739155081780815040950213965862634174001518151258894593085529357629740712010996437069415982922799495311468278848355085111 * (4417643811830717145415680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))) = N3.frac (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441) (15798653701537637443274428061657121551593277688872307140689967097128849317758891842593352911461537414075298970682111185213597824316626930507871206586725989089280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15798653701537637443274428061657121551593277688872307140689967097128849317758891842593352911461537414075298970682111185213597824316626930507871206586725989089280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441 : Int) * (7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640 : Int) = (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441 : Int) * 1 * 15798653701537637443274428061657121551593277688872307140689967097128849317758891842593352911461537414075298970682111185213597824316626930507871206586725989089280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2)))) = N3.frac (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441) (7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G031082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G031082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G031082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((125556988787 : Int) * 1099511627776 - (1004455910295 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G031082E2LogUp - q11EdgeS004G031082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1004455910295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1004455910295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1004455910295 : Int) = (1 : Int) * 1099511627776 * (1004455910295 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082E2LogUp - q11EdgeS004G031082E2LogDown) / q11EdgeS004G031082E2LogDown) = N3.frac (1) (1004455910295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-160066164334396893167899813303013976693592899242901688105890234751696115856394025980335794368639750738358681204965454162449504914557425448 : Int) * 7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640 - (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441 : Int) * 1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145) * (28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 : Int) = (-2618945556871581954977868176752474052573574012927541047793006110848727715581689319514620499788652284810704847303190465089527028394440446932493698106041099892449 : Int) * 1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 * 7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) = N3.frac (-2618945556871581954977868176752474052573574012927541047793006110848727715581689319514620499788652284810704847303190465089527028394440446932493698106041099892449) (28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2618945556871581954977868176752474052573574012927541047793006110848727715581689319514620499788652284810704847303190465089527028394440446932493698106041099892449 : Int) * 1 + (0 : Int) * 28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680) * (28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 : Int) = (-2618945556871581954977868176752474052573574012927541047793006110848727715581689319514620499788652284810704847303190465089527028394440446932493698106041099892449 : Int) * 28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) + ((q11EdgeS004G031082E2LogK : Rat) * L2.lo)) = N3.frac (-2618945556871581954977868176752474052573574012927541047793006110848727715581689319514620499788652284810704847303190465089527028394440446932493698106041099892449) (28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17378519071691401187601870867822833706752605457759537854758963806841734249534781026852688202607691155482828867750322303734957606748289623558658327245398587998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-160066164334396893167899813303013976693592899242901688105890234751696115856394025980335794368639750738358681204965454162449504914557425448 : Int) * 7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640 + (51726986159633558579093707761402717143311459286380499038417326109662773725810020023840674672907663259900149550678739159011909669243469656970441 : Int) * 1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145) * (17378519071691401187601870867822833706752605457759537854758963806841734249534781026852688202607691155482828867750322303734957606748289623558658327245398587998208 : Int) = (-1571367334122948945387981803663826683531830257584569198105382806435040860312778709192567906309103265987454347588195935493058194050211968507093674192358169265529 : Int) * 1770249914970012863806371409383651988324331293427774670814083304731317761831226105335446520874275518040531656254121601832352307909511219145 * 7899326850768818721637214030828560775796638844436153570344983548564424658879445921296676455730768707037649485341055592606798912158313465253935603293362994544640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) = N3.frac (-1571367334122948945387981803663826683531830257584569198105382806435040860312778709192567906309103265987454347588195935493058194050211968507093674192358169265529) (17378519071691401187601870867822833706752605457759537854758963806841734249534781026852688202607691155482828867750322303734957606748289623558658327245398587998208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17378519071691401187601870867822833706752605457759537854758963806841734249534781026852688202607691155482828867750322303734957606748289623558658327245398587998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1004455910295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1571367334122948945387981803663826683531830257584569198105382806435040860312778709192567906309103265987454347588195935493058194050211968507093674192358169265529 : Int) * 1004455910295 + (1 : Int) * 17378519071691401187601870867822833706752605457759537854758963806841734249534781026852688202607691155482828867750322303734957606748289623558658327245398587998208) * (86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 : Int) = (-7856836670528237599580842154580848847720864777764357792879648786886487177410542584423437198316037145818237487386070761229183124333738321187526280282917370551133 : Int) * 17378519071691401187601870867822833706752605457759537854758963806841734249534781026852688202607691155482828867750322303734957606748289623558658327245398587998208 * 1004455910295 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) + ((q11EdgeS004G031082E2LogUp - q11EdgeS004G031082E2LogDown) / q11EdgeS004G031082E2LogDown)) = N3.frac (-7856836670528237599580842154580848847720864777764357792879648786886487177410542584423437198316037145818237487386070761229183124333738321187526280282917370551133) (86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7856836670528237599580842154580848847720864777764357792879648786886487177410542584423437198316037145818237487386070761229183124333738321187526280282917370551133 : Int) * 1 + (0 : Int) * 86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040) * (86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 : Int) = (-7856836670528237599580842154580848847720864777764357792879648786886487177410542584423437198316037145818237487386070761229183124333738321187526280282917370551133 : Int) * 86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) + ((q11EdgeS004G031082E2LogUp - q11EdgeS004G031082E2LogDown) / q11EdgeS004G031082E2LogDown)) + ((q11EdgeS004G031082E2LogK : Rat) * L2.hi)) = N3.frac (-7856836670528237599580842154580848847720864777764357792879648786886487177410542584423437198316037145818237487386070761229183124333738321187526280282917370551133) (86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-99417945123 : Int) * 28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 ≤ (-2618945556871581954977868176752474052573574012927541047793006110848727715581689319514620499788652284810704847303190465089527028394440446932493698106041099892449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21445185919395524773442752926768241605373590357168252320624809152834898279669427266281837010394254883111806695059890914135399519669277257881509624541863756169216 rfl
  have hInt115 : (-2618945556871581954977868176752474052573574012927541047793006110848727715581689319514620499788652284810704847303190465089527028394440446932493698106041099892449 : Int) * 1099511627776 < ((-99417945123 : Int)+1) * 28964198452819001979336451446371389511254342429599229757931606344736223749224635044754480337679485259138048112917203839558262677913816039264430545408997646663680 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7519012533423477205893698519603147905880752072430977437306797191901325469555207778472643327285230376026241417857312925422863158244538781382920920867133890494463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) + ((q11EdgeS004G031082E2LogK : Rat) * L2.lo))) = N3.frac (-99417945123) 1099511627776 := root129_rdn_cert (-99417945123 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-99417945121 : Int)-1) * 86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 < (-7856836670528237599580842154580848847720864777764357792879648786886487177410542584423437198316037145818237487386070761229183124333738321187526280282917370551133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72559806053823470920596853828929871672203590578168051298133479424566197166857484159766354670291877753391761924854587272511556307457129849507879342328642820636671 rfl
  have hInt119 : (-7856836670528237599580842154580848847720864777764357792879648786886487177410542584423437198316037145818237487386070761229183124333738321187526280282917370551133 : Int) * 1099511627776 ≤ (-99417945121 : Int) * 86892595358457005938009354339114168533763027288797689273794819034208671247673905134263441013038455777414144338751611518674788033741448117793291636226992939991040 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14332789304633535017412500510184296861559436710629637975661339609642474080816420974497086342746578024022382413897024246163231726284318268285412293898350119354368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) + ((q11EdgeS004G031082E2LogUp - q11EdgeS004G031082E2LogDown) / q11EdgeS004G031082E2LogDown)) + ((q11EdgeS004G031082E2LogK : Rat) * L2.hi))) = N3.frac (-99417945121) 1099511627776 := root129_rup_cert (-99417945121 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082E2LogPositive.lo = N3.frac (-99417945123) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G031082E2LogPositive.hi = N3.frac (-99417945121) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-99417945123 : Int) * 1099511627776 = (-99417945123 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) + ((q11EdgeS004G031082E2LogK : Rat) * L2.lo))) = q11EdgeS004G031082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-99417945121 : Int) * 1099511627776 = (-99417945121 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082E2LogY * q11EdgeS004G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082E2LogY) * q11EdgeS004G031082E2LogP6) / ((1 : Rat) - (q11EdgeS004G031082E2LogY ^ 2))))) + ((q11EdgeS004G031082E2LogUp - q11EdgeS004G031082E2LogDown) / q11EdgeS004G031082E2LogDown)) + ((q11EdgeS004G031082E2LogK : Rat) * L2.hi))) = q11EdgeS004G031082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082E2LogValue : QI := ⟨((-99417945123 : Rat) / 1099511627776), ((-99417945121 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082E2LogValue_exact : logI q11EdgeS004G031082E2LogArgument = q11EdgeS004G031082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082E2LogArgument q11EdgeS004G031082E2LogK q11EdgeS004G031082E2LogPositive q11EdgeS004G031082E2LogValue q11EdgeS004G031082E2LogK_exact q11EdgeS004G031082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E2LogArgument = N3.frac (37264586080011263611530928476895039515601601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (37264586080011263611530928476895039515601601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37264586080011263611530928476895039515601600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082E2LogPositive.lo = N3.frac (-99417945123) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082E2LogPositive.hi = N3.frac (-99417945121) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G031082E2LogValue.lo = N3.frac (-99417945123) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082E2LogValue.hi = N3.frac (-99417945121) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-99417945123 : Int) * 1099511627776 = (-99417945123 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082E2LogPositive.lo = q11EdgeS004G031082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-99417945121 : Int) * 1099511627776 = (-99417945121 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G031082E2LogPositive.hi = q11EdgeS004G031082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082E2AtanMagnitude : Rat := ((949875484754226519199 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082E2AtanReduced : Rat := ((949875484754226519199 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082E2AtanRatio : Rat := ((-2230616023633093923204 : Rat) / 25070347335354226519199)
def q11EdgeS004G031082E2AtanDown : Rat := ((-48914125965 : Rat) / 549755813888)
def q11EdgeS004G031082E2AtanUp : Rat := ((-97828251929 : Rat) / 1099511627776)
def q11EdgeS004G031082E2AtanIndex : Nat := 1
theorem q11EdgeS004G031082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082E2AtanArgument = q11EdgeS004G031082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082E2AtanArgument = N3.frac (-949875484754226519199) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-949875484754226519199 : Int) * 1 < (0 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949875484754226519198 rfl
  have hBridge6 : q11EdgeS004G031082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G031082E2AtanArgument) = N3.frac (949875484754226519199) (6030117962650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-949875484754226519199) (6030117962650000000000))
  have hBridge8 : q11EdgeS004G031082E2AtanMagnitude = N3.frac (949875484754226519199) (6030117962650000000000) := rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (949875484754226519199 : Int) * 6030117962650000000000 = (949875484754226519199 : Int) * 6030117962650000000000 := rfl
  have hBridge12 : (-q11EdgeS004G031082E2AtanArgument) = q11EdgeS004G031082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G031082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082E2AtanMagnitude = q11EdgeS004G031082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G031082E2AtanMagnitude = N3.frac (949875484754226519199) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (949875484754226519199 : Int) * 1 ≤ (1 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5080242477895773480801 rfl
  have hBridge6 : q11EdgeS004G031082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082E2AtanReduced = N3.frac (949875484754226519199) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (949875484754226519199 : Int) * 6030117962650000000000 = (949875484754226519199 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082E2AtanMagnitude = q11EdgeS004G031082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082E2AtanIndex_exact : atIdx q11EdgeS004G031082E2AtanReduced = q11EdgeS004G031082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G031082E2AtanReduced = N3.frac (949875484754226519199) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt12 : (1 : Int) * 6030117962650000000000 ≤ (949875484754226519199 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1568885915383812153592 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (949875484754226519199 : Int) * 8 < (3 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10491350009916187846407 rfl
  have hBridge25 : q11EdgeS004G031082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G031082E2AtanIndex]
theorem q11EdgeS004G031082E2AtanRatio_exact : (q11EdgeS004G031082E2AtanReduced - (q11EdgeS004G031082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082E2AtanReduced * ((q11EdgeS004G031082E2AtanIndex : Rat) / 4)) = q11EdgeS004G031082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G031082E2AtanReduced = N3.frac (949875484754226519199) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G031082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G031082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((949875484754226519199 : Int) * 4 - (1 : Int) * 6030117962650000000000) * (6030117962650000000000 : Int) = (-557654005908273480801 : Int) * 6030117962650000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082E2AtanReduced - ((q11EdgeS004G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-557654005908273480801) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (949875484754226519199 : Int) * (1 : Int) * (24120471850600000000000 : Int) = (949875484754226519199 : Int) * 6030117962650000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082E2AtanReduced * ((q11EdgeS004G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (949875484754226519199) (24120471850600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 24120471850600000000000 + (949875484754226519199 : Int) * 1) * (24120471850600000000000 : Int) = (25070347335354226519199 : Int) * 1 * 24120471850600000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082E2AtanReduced * ((q11EdgeS004G031082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (25070347335354226519199) (24120471850600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25070347335354226519199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25070347335354226519199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-557654005908273480801 : Int) * 24120471850600000000000 * (25070347335354226519199 : Int) = (-2230616023633093923204 : Int) * 6030117962650000000000 * (25070347335354226519199 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082E2AtanReduced - ((q11EdgeS004G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082E2AtanReduced * ((q11EdgeS004G031082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2230616023633093923204) (25070347335354226519199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082E2AtanRatio = N3.frac (-2230616023633093923204) (25070347335354226519199) := rfl
  have hInt35 : (25070347335354226519199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25070347335354226519199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2230616023633093923204 : Int) * 25070347335354226519199 = (-2230616023633093923204 : Int) * 25070347335354226519199 := rfl
  have hBridge38 : ((q11EdgeS004G031082E2AtanReduced - ((q11EdgeS004G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082E2AtanReduced * ((q11EdgeS004G031082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082E2AtanDown_exact : rdn q11EdgeS004G031082E2AtanRatio = q11EdgeS004G031082E2AtanDown := by
  have hBridge1 : q11EdgeS004G031082E2AtanRatio = N3.frac (-2230616023633093923204) (25070347335354226519199) := rfl
  have hInt2 : 0 < (25070347335354226519199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-97828251930 : Int) * 25070347335354226519199 ≤ (-2230616023633093923204 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7585882825362776489766 rfl
  have hInt4 : (-2230616023633093923204 : Int) * 1099511627776 < ((-97828251930 : Int)+1) * 25070347335354226519199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17484464509991450029432 rfl
  have hBridge5 : (rdn q11EdgeS004G031082E2AtanRatio) = N3.frac (-97828251930) 1099511627776 := root129_rdn_cert (-97828251930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97828251930 : Int) * 549755813888 = (-48914125965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082E2AtanRatio) = q11EdgeS004G031082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082E2AtanUp_exact : rup q11EdgeS004G031082E2AtanRatio = q11EdgeS004G031082E2AtanUp := by
  have hBridge1 : q11EdgeS004G031082E2AtanRatio = N3.frac (-2230616023633093923204) (25070347335354226519199) := rfl
  have hInt2 : 0 < (25070347335354226519199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-97828251929 : Int)-1) * 25070347335354226519199 < (-2230616023633093923204 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7585882825362776489765 rfl
  have hInt4 : (-2230616023633093923204 : Int) * 1099511627776 ≤ (-97828251929 : Int) * 25070347335354226519199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17484464509991450029433 rfl
  have hBridge5 : (rup q11EdgeS004G031082E2AtanRatio) = N3.frac (-97828251929) 1099511627776 := root129_rup_cert (-97828251929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082E2AtanUp = N3.frac (-97828251929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97828251929 : Int) * 1099511627776 = (-97828251929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082E2AtanRatio) = q11EdgeS004G031082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082E2AtanH0 : Rat := ((193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS004G031082E2AtanH1 : Rat := ((639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037 : Rat) / (231 * 2 ^ 312))
def q11EdgeS004G031082E2AtanH2 : Rat := ((2113791236277066288639962494516334772247643402396506862263100032691898293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G031082E2AtanH3 : Rat := ((998635783945666621932302799852348078775001588471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G031082E2AtanH4 : Rat := ((3303012678469951245810959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G031082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082E2AtanP1 : Rat := ((2392591718919887181225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G031082E2AtanP2 : Rat := ((5724495133444020427432792615282075992500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G031082E2AtanP3 : Rat := ((13696379651275357783538569790257926515505450227831394170300765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G031082E2AtanP4 : Rat := ((32769844532824273240780356161538770735279242287032101658459448631313962651240625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G031082E2AtanP5 : Rat := ((78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G031082E2AtanP6 : Rat := ((187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G031082E2AtanH6_exact : hsum (-q11EdgeS004G031082E2AtanDown ^ 2) 6 0 = q11EdgeS004G031082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge8 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (-2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082E2AtanH5_exact : hsum (-q11EdgeS004G031082E2AtanDown ^ 2) 5 1 = q11EdgeS004G031082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge8 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (-2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2392591718919887181225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH6)) = q11EdgeS004G031082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E2AtanDown ^ 2) 5 0 q11EdgeS004G031082E2AtanH6 q11EdgeS004G031082E2AtanH5 q11EdgeS004G031082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6d0e4f7b967dec9b : q11EdgeS004G031082E2AtanH4 = N3.frac (3303012678469951245810959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanH4_exact : hsum (-q11EdgeS004G031082E2AtanDown ^ 2) 4 2 = q11EdgeS004G031082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge8 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (-2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E2AtanH4 = N3.frac (3303012678469951245810959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d0e4f7b967dec9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2392591718919887181225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2392591718919887181225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH5) = N3.frac (-2392591718919887181225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2392591718919887181225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303012678469951245810959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH5)) = N3.frac (3303012678469951245810959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303012678469951245810959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303012678469951245810959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH5)) = q11EdgeS004G031082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E2AtanDown ^ 2) 4 1 q11EdgeS004G031082E2AtanH5 q11EdgeS004G031082E2AtanH4 q11EdgeS004G031082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9afb6fd0479bf637 : q11EdgeS004G031082E2AtanH3 = N3.frac (998635783945666621932302799852348078775001588471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanH3_exact : hsum (-q11EdgeS004G031082E2AtanDown ^ 2) 3 3 = q11EdgeS004G031082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge8 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (-2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E2AtanH3 = N3.frac (998635783945666621932302799852348078775001588471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9afb6fd0479bf637
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E2AtanH4 = N3.frac (3303012678469951245810959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d0e4f7b967dec9b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2392591718919887181225 : Int) * (3303012678469951245810959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-878084531332733476104360377156642462636004975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH4) = N3.frac (-878084531332733476104360377156642462636004975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-878084531332733476104360377156642462636004975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998635783945666621932302799852348078775001588471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH4)) = N3.frac (998635783945666621932302799852348078775001588471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998635783945666621932302799852348078775001588471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998635783945666621932302799852348078775001588471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH4)) = q11EdgeS004G031082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E2AtanDown ^ 2) 3 2 q11EdgeS004G031082E2AtanH4 q11EdgeS004G031082E2AtanH3 q11EdgeS004G031082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b74fe0e9b4e776ae : q11EdgeS004G031082E2AtanH2 = N3.frac (2113791236277066288639962494516334772247643402396506862263100032691898293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanH2_exact : hsum (-q11EdgeS004G031082E2AtanDown ^ 2) 2 4 = q11EdgeS004G031082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge8 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (-2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E2AtanH2 = N3.frac (2113791236277066288639962494516334772247643402396506862263100032691898293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b74fe0e9b4e776ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E2AtanH3 = N3.frac (998635783945666621932302799852348078775001588471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9afb6fd0479bf637
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2392591718919887181225 : Int) * (998635783945666621932302799852348078775001588471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2389327706885471577988462212997813421459632206394439345391485647656975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH3) = N3.frac (-2389327706885471577988462212997813421459632206394439345391485647656975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2389327706885471577988462212997813421459632206394439345391485647656975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2113791236277066288639962494516334772247643402396506862263100032691898293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH3)) = N3.frac (2113791236277066288639962494516334772247643402396506862263100032691898293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2113791236277066288639962494516334772247643402396506862263100032691898293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2113791236277066288639962494516334772247643402396506862263100032691898293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH3)) = q11EdgeS004G031082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E2AtanDown ^ 2) 2 3 q11EdgeS004G031082E2AtanH3 q11EdgeS004G031082E2AtanH2 q11EdgeS004G031082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e84347060f21f6ee : q11EdgeS004G031082E2AtanH1 = N3.frac (639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanH1_exact : hsum (-q11EdgeS004G031082E2AtanDown ^ 2) 1 5 = q11EdgeS004G031082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge8 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (-2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E2AtanH1 = N3.frac (639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e84347060f21f6ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E2AtanH2 = N3.frac (2113791236277066288639962494516334772247643402396506862263100032691898293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b74fe0e9b4e776ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2392591718919887181225 : Int) * (2113791236277066288639962494516334772247643402396506862263100032691898293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1011487881488387883514798043915978065953095712590512143572070196507547502986658608728431829785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH2) = N3.frac (-1011487881488387883514798043915978065953095712590512143572070196507547502986658608728431829785) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1011487881488387883514798043915978065953095712590512143572070196507547502986658608728431829785 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH2)) = N3.frac (639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH2)) = q11EdgeS004G031082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E2AtanDown ^ 2) 1 4 q11EdgeS004G031082E2AtanH2 q11EdgeS004G031082E2AtanH1 q11EdgeS004G031082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7f6c26735dc1f7e2 : q11EdgeS004G031082E2AtanH0 = N3.frac (193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanH0_exact : hsum (-q11EdgeS004G031082E2AtanDown ^ 2) 0 6 = q11EdgeS004G031082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge8 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (-2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E2AtanH0 = N3.frac (193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f6c26735dc1f7e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E2AtanH1 = N3.frac (639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e84347060f21f6ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2392591718919887181225 : Int) * (639430387003621072069833228427062662772485432477315429529917398013254384385998314610408769722037 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-509965282923534143111645320610041252956695925795032495845275252978699312124875691180177020338694848504730247565051775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH1) = N3.frac (-509965282923534143111645320610041252956695925795032495845275252978699312124875691180177020338694848504730247565051775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-509965282923534143111645320610041252956695925795032495845275252978699312124875691180177020338694848504730247565051775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH1)) = N3.frac (193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082E2AtanDown ^ 2)) * q11EdgeS004G031082E2AtanH1)) = q11EdgeS004G031082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E2AtanDown ^ 2) 0 5 q11EdgeS004G031082E2AtanH1 q11EdgeS004G031082E2AtanH0 q11EdgeS004G031082E2AtanH1_exact hBridge33
theorem q11EdgeS004G031082E2AtanP0_exact : (q11EdgeS004G031082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf4f8de8244ca159 : q11EdgeS004G031082E2AtanP1 = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanP1_exact : (q11EdgeS004G031082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G031082E2AtanP1 = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf4f8de8244ca159
  have hBridge2 : q11EdgeS004G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge10 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2392591718919887181225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E2AtanP0 * (q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2392591718919887181225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2392591718919887181225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E2AtanP0 * (q11EdgeS004G031082E2AtanDown ^ 2)) = q11EdgeS004G031082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2AtanDown ^ 2) 0 q11EdgeS004G031082E2AtanP0 q11EdgeS004G031082E2AtanP1 q11EdgeS004G031082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd4bf51612619d96 : q11EdgeS004G031082E2AtanP2 = N3.frac (5724495133444020427432792615282075992500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanP2_exact : (q11EdgeS004G031082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G031082E2AtanP2 = N3.frac (5724495133444020427432792615282075992500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd4bf51612619d96
  have hBridge2 : q11EdgeS004G031082E2AtanP1 = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf4f8de8244ca159
  have hBridge3 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge10 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2392591718919887181225 : Int) * (2392591718919887181225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5724495133444020427432792615282075992500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E2AtanP1 * (q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (5724495133444020427432792615282075992500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5724495133444020427432792615282075992500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5724495133444020427432792615282075992500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E2AtanP1 * (q11EdgeS004G031082E2AtanDown ^ 2)) = q11EdgeS004G031082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2AtanDown ^ 2) 1 q11EdgeS004G031082E2AtanP1 q11EdgeS004G031082E2AtanP2 q11EdgeS004G031082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9d56ea45ef79584d : q11EdgeS004G031082E2AtanP3 = N3.frac (13696379651275357783538569790257926515505450227831394170300765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanP3_exact : (q11EdgeS004G031082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G031082E2AtanP3 = N3.frac (13696379651275357783538569790257926515505450227831394170300765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9d56ea45ef79584d
  have hBridge2 : q11EdgeS004G031082E2AtanP2 = N3.frac (5724495133444020427432792615282075992500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd4bf51612619d96
  have hBridge3 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge10 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5724495133444020427432792615282075992500625 : Int) * (2392591718919887181225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13696379651275357783538569790257926515505450227831394170300765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E2AtanP2 * (q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (13696379651275357783538569790257926515505450227831394170300765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13696379651275357783538569790257926515505450227831394170300765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13696379651275357783538569790257926515505450227831394170300765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E2AtanP2 * (q11EdgeS004G031082E2AtanDown ^ 2)) = q11EdgeS004G031082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2AtanDown ^ 2) 2 q11EdgeS004G031082E2AtanP2 q11EdgeS004G031082E2AtanP3 q11EdgeS004G031082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0320b95718cb761 : q11EdgeS004G031082E2AtanP4 = N3.frac (32769844532824273240780356161538770735279242287032101658459448631313962651240625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanP4_exact : (q11EdgeS004G031082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G031082E2AtanP4 = N3.frac (32769844532824273240780356161538770735279242287032101658459448631313962651240625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0320b95718cb761
  have hBridge2 : q11EdgeS004G031082E2AtanP3 = N3.frac (13696379651275357783538569790257926515505450227831394170300765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9d56ea45ef79584d
  have hBridge3 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge10 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13696379651275357783538569790257926515505450227831394170300765625 : Int) * (2392591718919887181225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (32769844532824273240780356161538770735279242287032101658459448631313962651240625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E2AtanP3 * (q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (32769844532824273240780356161538770735279242287032101658459448631313962651240625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32769844532824273240780356161538770735279242287032101658459448631313962651240625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (32769844532824273240780356161538770735279242287032101658459448631313962651240625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E2AtanP3 * (q11EdgeS004G031082E2AtanDown ^ 2)) = q11EdgeS004G031082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2AtanDown ^ 2) 3 q11EdgeS004G031082E2AtanP3 q11EdgeS004G031082E2AtanP4 q11EdgeS004G031082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1995305f89e2f554 : q11EdgeS004G031082E2AtanP5 = N3.frac (78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanP5_exact : (q11EdgeS004G031082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G031082E2AtanP5 = N3.frac (78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1995305f89e2f554
  have hBridge2 : q11EdgeS004G031082E2AtanP4 = N3.frac (32769844532824273240780356161538770735279242287032101658459448631313962651240625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0320b95718cb761
  have hBridge3 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge10 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32769844532824273240780356161538770735279242287032101658459448631313962651240625390625 : Int) * (2392591718919887181225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E2AtanP4 * (q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E2AtanP4 * (q11EdgeS004G031082E2AtanDown ^ 2)) = q11EdgeS004G031082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2AtanDown ^ 2) 4 q11EdgeS004G031082E2AtanP4 q11EdgeS004G031082E2AtanP5 q11EdgeS004G031082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5cfac36b434e72aa : q11EdgeS004G031082E2AtanP6 = N3.frac (187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanP6_exact : (q11EdgeS004G031082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G031082E2AtanP6 = N3.frac (187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5cfac36b434e72aa
  have hBridge2 : q11EdgeS004G031082E2AtanP5 = N3.frac (78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1995305f89e2f554
  have hBridge3 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48914125965 : Int) * (-48914125965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2392591718919887181225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E2AtanDown ^ 2) = (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanDown) := pow_two q11EdgeS004G031082E2AtanDown
  have hBridge10 : (q11EdgeS004G031082E2AtanDown ^ 2) = N3.frac (2392591718919887181225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78404858659527495221741297708908570545919346083495928078835923799816132374546728105984556483538195791015625 : Int) * (2392591718919887181225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E2AtanP5 * (q11EdgeS004G031082E2AtanDown ^ 2)) = N3.frac (187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E2AtanP5 * (q11EdgeS004G031082E2AtanDown ^ 2)) = q11EdgeS004G031082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E2AtanDown ^ 2) 5 q11EdgeS004G031082E2AtanP5 q11EdgeS004G031082E2AtanP6 q11EdgeS004G031082E2AtanP5_exact hBridge19
def q11EdgeS004G031082E2AtanSeries : QI := ⟨((-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665 : Rat) / (1001 * 2 ^ 507)), ((-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS004G031082E2AtanShifted : QI := ⟨((31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Rat) / (477313995361328125 * 2 ^ 507)), ((31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G031082E2AtanPositive : QI := ⟨((31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Rat) / (477313995361328125 * 2 ^ 507)), ((31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G031082E2AtanValue : QI := ⟨((-1342074745 : Rat) / 8589934592), ((-85892783679 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_08a5ed52fcb038f9 : q11EdgeS004G031082E2AtanSeries.lo = N3.frac (-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e57863877f5050d0 : q11EdgeS004G031082E2AtanSeries.hi = N3.frac (-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanSeries_exact : atser q11EdgeS004G031082E2AtanRatio = q11EdgeS004G031082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082E2AtanRatio q11EdgeS004G031082E2AtanDown q11EdgeS004G031082E2AtanUp q11EdgeS004G031082E2AtanH0 q11EdgeS004G031082E2AtanP6 q11EdgeS004G031082E2AtanSeries
    q11EdgeS004G031082E2AtanDown_exact q11EdgeS004G031082E2AtanUp_exact q11EdgeS004G031082E2AtanH0_exact q11EdgeS004G031082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E2AtanDown = N3.frac (-48914125965) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G031082E2AtanUp = N3.frac (-97828251929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082E2AtanH0 = N3.frac (193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f6c26735dc1f7e2
  have hBridge7 : q11EdgeS004G031082E2AtanP6 = N3.frac (187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5cfac36b434e72aa
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-48914125965 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48914125964 rfl
  have hBridge11 : q11EdgeS004G031082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-48914125965 : Int) * (193663121252908459414999464292897687578476259199058688683803914643144217577813378201869327083734169429390332488666937473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-9472862307739833006439374006830317145070803565224746707707304736214864282262530770628421463443559266043850896503886514485100786445 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanH0) = N3.frac (-9472862307739833006439374006830317145070803565224746707707304736214864282262530770628421463443559266043850896503886514485100786445) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G031082E2AtanDown) = N3.frac (48914125965) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-48914125965) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (48914125965 : Int) * (187590815551869691287480082006819279393006821666077900703088795138524875765613928853679731732877307303270192224413272461181640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9175840781781235070901463758710088221220064415078825602493647389985885397485215531507438451749368341322172638894714357384104342276611328125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G031082E2AtanDown) * q11EdgeS004G031082E2AtanP6) = N3.frac (9175840781781235070901463758710088221220064415078825602493647389985885397485215531507438451749368341322172638894714357384104342276611328125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9175840781781235070901463758710088221220064415078825602493647389985885397485215531507438451749368341322172638894714357384104342276611328125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (9175840781781235070901463758710088221220064415078825602493647389985885397485215531507438451749368341322172638894714357384104342276611328125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G031082E2AtanDown) * q11EdgeS004G031082E2AtanP6) / (13 : Rat)) = N3.frac (9175840781781235070901463758710088221220064415078825602493647389985885397485215531507438451749368341322172638894714357384104342276611328125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-9472862307739833006439374006830317145070803565224746707707304736214864282262530770628421463443559266043850896503886514485100786445 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (9175840781781235070901463758710088221220064415078825602493647389985885397485215531507438451749368341322172638894714357384104342276611328125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanH0) - (((-q11EdgeS004G031082E2AtanDown) * q11EdgeS004G031082E2AtanP6) / (13 : Rat))) = N3.frac (-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-9472862307739833006439374006830317145070803565224746707707304736214864282262530770628421463443559266043850896503886514485100786445 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (9175840781781235070901463758710088221220064415078825602493647389985885397485215531507438451749368341322172638894714357384104342276611328125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-37218960445812235355528868441024985700516772697669682934164059807918703060233038474355824664907649118723111730990931232433570106884866583724926358973133415 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanH0) + (((-q11EdgeS004G031082E2AtanDown) * q11EdgeS004G031082E2AtanP6) / (13 : Rat))) = N3.frac (-37218960445812235355528868441024985700516772697669682934164059807918703060233038474355824664907649118723111730990931232433570106884866583724926358973133415) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-97828251929 : Int) * 549755813888 - (-48914125965 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G031082E2AtanUp - q11EdgeS004G031082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-37218960445812235355528868441024985700516772697669682934164059807918703060233038474355824664907649118723111730990931232433570106884866583724926358973133415 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanH0) + (((-q11EdgeS004G031082E2AtanDown) * q11EdgeS004G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G031082E2AtanUp - q11EdgeS004G031082E2AtanDown)) = N3.frac (-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G031082E2AtanSeries.lo = N3.frac (-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08a5ed52fcb038f9
  have hBridge53 : q11EdgeS004G031082E2AtanSeries.hi = N3.frac (-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e57863877f5050d0
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanH0) - (((-q11EdgeS004G031082E2AtanDown) * q11EdgeS004G031082E2AtanP6) / (13 : Rat))) = q11EdgeS004G031082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G031082E2AtanDown * q11EdgeS004G031082E2AtanH0) + (((-q11EdgeS004G031082E2AtanDown) * q11EdgeS004G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G031082E2AtanUp - q11EdgeS004G031082E2AtanDown)) = q11EdgeS004G031082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fc4678dc7397fb63 : q11EdgeS004G031082E2AtanShifted.lo = N3.frac (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1405a08844a77a0c : q11EdgeS004G031082E2AtanShifted.hi = N3.frac (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanShifted_exact : atanS q11EdgeS004G031082E2AtanReduced = q11EdgeS004G031082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082E2AtanReduced q11EdgeS004G031082E2AtanRatio q11EdgeS004G031082E2AtanIndex q11EdgeS004G031082E2AtanSeries q11EdgeS004G031082E2AtanShifted
    q11EdgeS004G031082E2AtanIndex_exact q11EdgeS004G031082E2AtanRatio_exact q11EdgeS004G031082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082E2AtanSeries.lo = N3.frac (-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08a5ed52fcb038f9
  have hBridge9 : q11EdgeS004G031082E2AtanSeries.hi = N3.frac (-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e57863877f5050d0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-37218960445813648435009262751225904525935614051255750824083981947061487081931096300707037388099501264244681133715494847019959892895903735793636957117664665 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G031082E2AtanSeries.lo) = N3.frac (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-37218960445430781461624289800447229496046196590241173810530315164118652264751471444258341097312382223072897441057949450444736118906553177517044575087440487 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G031082E2AtanSeries.hi) = N3.frac (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082E2AtanShifted.lo = N3.frac (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc4678dc7397fb63
  have hBridge21 : q11EdgeS004G031082E2AtanShifted.hi = N3.frac (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1405a08844a77a0c
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G031082E2AtanSeries.lo) = q11EdgeS004G031082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G031082E2AtanSeries.hi) = q11EdgeS004G031082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_50f1c2aff4e10974 : q11EdgeS004G031082E2AtanPositive.lo = N3.frac (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaeaf2c0d8b6b668 : q11EdgeS004G031082E2AtanPositive.hi = N3.frac (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E2AtanPositive_exact : atanP q11EdgeS004G031082E2AtanMagnitude = q11EdgeS004G031082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082E2AtanMagnitude q11EdgeS004G031082E2AtanReduced q11EdgeS004G031082E2AtanShifted q11EdgeS004G031082E2AtanPositive
    q11EdgeS004G031082E2AtanReduced_exact q11EdgeS004G031082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E2AtanMagnitude = N3.frac (949875484754226519199) (6030117962650000000000) := rfl
  have hInt5 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (949875484754226519199 : Int) * 1 ≤ (1 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5080242477895773480801 rfl
  have hBridge8 : q11EdgeS004G031082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082E2AtanShifted.lo = N3.frac (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc4678dc7397fb63
  have hBridge10 : q11EdgeS004G031082E2AtanShifted.hi = N3.frac (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1405a08844a77a0c
  have hBridge11 : q11EdgeS004G031082E2AtanPositive.lo = N3.frac (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50f1c2aff4e10974
  have hBridge12 : q11EdgeS004G031082E2AtanPositive.hi = N3.frac (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaeaf2c0d8b6b668
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G031082E2AtanShifted.lo = q11EdgeS004G031082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G031082E2AtanShifted.hi = q11EdgeS004G031082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G031082E2AtanValue_exact : atanI q11EdgeS004G031082E2AtanArgument = q11EdgeS004G031082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082E2AtanArgument q11EdgeS004G031082E2AtanMagnitude q11EdgeS004G031082E2AtanPositive q11EdgeS004G031082E2AtanValue
    q11EdgeS004G031082E2AtanMagnitude_exact q11EdgeS004G031082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E2AtanArgument = N3.frac (-949875484754226519199) (6030117962650000000000) := rfl
  have hInt5 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-949875484754226519199 : Int) * 1 < (0 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949875484754226519198 rfl
  have hBridge8 : q11EdgeS004G031082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082E2AtanPositive.lo = N3.frac (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50f1c2aff4e10974
  have hBridge10 : q11EdgeS004G031082E2AtanPositive.hi = N3.frac (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaeaf2c0d8b6b668
  have hBridge11 : (-q11EdgeS004G031082E2AtanPositive.hi) = N3.frac (-31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-171785567360 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115962413758417463796707738630282126730943308650857820317229190537960083275666044518933677307576241751117338359107051860983159185127385991073095308320513694558287942385664 rfl
  have hInt14 : (-31246315758637479172729307552100091371513196581138510177974306788984740164544876356797835466067533489720269772884166323419800311941978734077847124083473609129868679070061 : Int) * 1099511627776 < ((-171785567360 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84029285369026262514522906299187279480534882760830891491411840923479731800083420168453612879083307889265814156254742028190819928790538718789078526943486305441712057614335 rfl
  have hBridge15 : (rdn (-q11EdgeS004G031082E2AtanPositive.hi)) = N3.frac (-171785567360) 1099511627776 := root129_rdn_cert (-171785567360 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G031082E2AtanPositive.lo) = N3.frac (-31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-171785567358 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 116703274812820833201934448552076115112226045592343061872501857453438331986953299236930892301968481586108771333441690882121635258217711110286942377529256243000282963771391 rfl
  have hInt19 : (-31246315758454913972770602158120204000005782049447516744067706501025809944954949079580190224845821699679323311475259247409057460628796574733588644333962564969848921243283 : Int) * 1099511627776 ≤ (-171785567358 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83288424314622893109296196377393291099252145819345649936139174008001483088796165450456397884691068054274381181920103007052343855700213599575231457734743756999717036228608 rfl
  have hBridge20 : (rup (-q11EdgeS004G031082E2AtanPositive.lo)) = N3.frac (-171785567358) 1099511627776 := root129_rup_cert (-171785567358 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G031082E2AtanValue.lo = N3.frac (-1342074745) (8589934592) := rfl
  have hBridge22 : q11EdgeS004G031082E2AtanValue.hi = N3.frac (-85892783679) (549755813888) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-171785567360 : Int) * 8589934592 = (-1342074745 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G031082E2AtanPositive.hi)) = q11EdgeS004G031082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-171785567358 : Int) * 549755813888 = (-85892783679 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G031082E2AtanPositive.lo)) = q11EdgeS004G031082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G031082E2 : EV := ⟨⟨((8725704287 : Rat) / 1099511627776), ((4362852145 : Rat) / 549755813888)⟩, ⟨((-99417945123 : Rat) / 2199023255552), ((-99417945121 : Rat) / 2199023255552)⟩, ⟨((-1342074745 : Rat) / 8589934592), ((-85892783679 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G031082E2AtU_exact : edge q11EdgeS004G031082E2U q11EdgeS004G031082Y = q11EdgeS004G031082E2 := by
  refine q11Edge082_exact q11EdgeS004G031082E2U q11EdgeS004G031082Y q11EdgeS004G031082E2LogArgument q11EdgeS004G031082E2AtanArgument q11EdgeS004G031082E2LogValue q11EdgeS004G031082E2AtanValue q11EdgeS004G031082E2
    q11EdgeS004G031082E2LogArgument_exact q11EdgeS004G031082E2AtanArgument_exact q11EdgeS004G031082E2LogValue_exact q11EdgeS004G031082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E2U = N3.frac (-949875484754226519199) (6386789826413462245000) := rfl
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
  have hInt16 : 0 < (6386789826413462245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6386789826413462244999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-949875484754226519199 : Int) * 1 < (0 : Int) * 6386789826413462245000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949875484754226519198 rfl
  have hBridge19 : q11EdgeS004G031082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082E2LogValue.lo = N3.frac (-99417945123) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082E2LogValue.hi = N3.frac (-99417945121) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-99417945123 : Int) * (2199023255552 : Int) = (-99417945123 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.lo) = N3.frac (-99417945123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-99417945121 : Int) * (2199023255552 : Int) = (-99417945121 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.hi) = N3.frac (-99417945121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082E2AtanValue.lo = N3.frac (-1342074745) (8589934592) := rfl
  have hBridge37 : q11EdgeS004G031082E2AtanValue.hi = N3.frac (-85892783679) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-99417945121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2298441200673 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2298441200673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-949875484754226519199 : Int) * (-2298441200673 : Int) * (14044699356606124705999738634240000 : Int) = (2183232949668352307099167046220927 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.hi) - (1 : Rat))) = N3.frac (2183232949668352307099167046220927) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85722041971472929113767936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (-1342074745 : Int) * (85722041971472929113767936 : Int) = (-12645107854755341053515625 : Int) * 1277357965282692449 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082E2AtanValue.lo) = N3.frac (-12645107854755341053515625) (85722041971472929113767936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85722041971472929113767936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2183232949668352307099167046220927 : Int) * 85722041971472929113767936 + (-12645107854755341053515625 : Int) * 14044699356606124705999738634240000) * (14044699356606124705999738634240000 : Int) = (111458478745237228891167046220927 : Int) * 14044699356606124705999738634240000 * 85722041971472929113767936 := rfl
  have hBridge57 : ((q11EdgeS004G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E2AtanValue.lo)) = N3.frac (111458478745237228891167046220927) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-99417945123 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2298441200675 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2298441200675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (561787974264244988239989545369600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-949875484754226519199 : Int) * (-2298441200675 : Int) * (561787974264244988239989545369600 : Int) = (87329317986810082322747019970373 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.lo) - (1 : Rat))) = N3.frac (87329317986810082322747019970373) (561787974264244988239989545369600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (-85892783679 : Int) * (5486210686174267463281147904 : Int) = (-809286902694919768108359375 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082E2AtanValue.hi) = N3.frac (-809286902694919768108359375) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (561787974264244988239989545369600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (561787974264244988239989545369600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((87329317986810082322747019970373 : Int) * 5486210686174267463281147904 + (-809286902694919768108359375 : Int) * 561787974264244988239989545369600) * (561787974264244988239989545369600 : Int) = (4458339150850298068451019970373 : Int) * 561787974264244988239989545369600 * 5486210686174267463281147904 := rfl
  have hBridge77 : ((q11EdgeS004G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E2AtanValue.hi)) = N3.frac (4458339150850298068451019970373) (561787974264244988239989545369600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14044699356606124705999738634240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (8725704287 : Int) * 14044699356606124705999738634240000 ≤ (111458478745237228891167046220927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9048279427804040517033782098788352 rfl
  have hInt80 : (111458478745237228891167046220927 : Int) * 1099511627776 < ((8725704287 : Int)+1) * 14044699356606124705999738634240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4996419928802084188965956535451647 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E2AtanValue.lo))) = N3.frac (8725704287) 1099511627776 := root129_rdn_cert (8725704287 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (561787974264244988239989545369600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((8725704290 : Int)-1) * 561787974264244988239989545369600 < (4458339150850298068451019970373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382736730504938301205621713666047 rfl
  have hInt84 : (4458339150850298068451019970373 : Int) * 1099511627776 ≤ (8725704290 : Int) * 561787974264244988239989545369600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179051243759306687034367831703552 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E2AtanValue.hi))) = N3.frac (8725704290) 1099511627776 := root129_rup_cert (8725704290 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082E2.g.lo = N3.frac (8725704287) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8725704287 : Int) * 1099511627776 = (8725704287 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E2AtanValue.lo))) = q11EdgeS004G031082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082E2.g.hi = N3.frac (4362852145) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8725704290 : Int) * 549755813888 = (4362852145 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E2AtanValue.hi))) = q11EdgeS004G031082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082E2.l.lo = N3.frac (-99417945123) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-99417945123 : Int) * 2199023255552 = (-99417945123 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.lo) = q11EdgeS004G031082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082E2.l.hi = N3.frac (-99417945121) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-99417945121 : Int) * 2199023255552 = (-99417945121 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E2LogValue.hi) = q11EdgeS004G031082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082E2.a.lo = N3.frac (-1342074745) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-1342074745 : Int) * 8589934592 = (-1342074745 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS004G031082E2AtanValue.lo = q11EdgeS004G031082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082E2.a.hi = N3.frac (-85892783679) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-85892783679 : Int) * 549755813888 = (-85892783679 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G031082E2AtanValue.hi = q11EdgeS004G031082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082E2_exact : edge (q11EdgeS004G031082X - 2) q11EdgeS004G031082Y = q11EdgeS004G031082E2 := by
  rw [q11EdgeS004G031082E2U_exact]
  exact q11EdgeS004G031082E2AtU_exact

end Li2Lean.P0.Q11Data
end
