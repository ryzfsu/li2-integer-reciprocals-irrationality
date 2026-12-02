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
def q11EdgeS004G031082P00U : Rat := ((10227006711469332409551 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082P00LogArgument : Rat := ((140953988919912955720578527904176947596021601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082P00AtanArgument : Rat := ((10227006711469332409551 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082P00U_exact : q11EdgeS004G031082X - pinnedEdge 0 = q11EdgeS004G031082P00U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (8 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (10227006711469332409551 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 0) = N3.frac (10227006711469332409551) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P00U = N3.frac (10227006711469332409551) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10227006711469332409551 : Int) * 6386789826413462245000 = (10227006711469332409551 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 0) = q11EdgeS004G031082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P00LogArgument_exact : q11EdgeS004G031082P00U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P00LogArgument := by
  have hBridge1 : q11EdgeS004G031082P00U = N3.frac (10227006711469332409551) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10227006711469332409551 : Int) * (10227006711469332409551 : Int) * (40791084286778503195773189768040440025000000 : Int) = (104591666276438768925556027904176947596021601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082P00U * q11EdgeS004G031082P00U) = N3.frac (104591666276438768925556027904176947596021601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00U ^ 2) = (q11EdgeS004G031082P00U * q11EdgeS004G031082P00U) := pow_two q11EdgeS004G031082P00U
  have hBridge8 : (q11EdgeS004G031082P00U ^ 2) = N3.frac (104591666276438768925556027904176947596021601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((104591666276438768925556027904176947596021601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (140953988919912955720578527904176947596021601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P00U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (140953988919912955720578527904176947596021601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P00LogArgument = N3.frac (140953988919912955720578527904176947596021601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140953988919912955720578527904176947596021601 : Int) * 40791084286778503195773189768040440025000000 = (140953988919912955720578527904176947596021601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082P00U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P00AtanArgument_exact : q11EdgeS004G031082P00U / q11EdgeS004G031082Y = q11EdgeS004G031082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P00U = N3.frac (10227006711469332409551) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10227006711469332409551 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (10227006711469332409551 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P00U / q11EdgeS004G031082Y) = N3.frac (10227006711469332409551) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P00AtanArgument = N3.frac (10227006711469332409551) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10227006711469332409551 : Int) * 6030117962650000000000 = (10227006711469332409551 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P00U / q11EdgeS004G031082Y) = q11EdgeS004G031082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P00LogK : Int := 2
def q11EdgeS004G031082P00LogDown : Rat := ((59365205239 : Rat) / 68719476736)
def q11EdgeS004G031082P00LogUp : Rat := ((949843283825 : Rat) / 1099511627776)
def q11EdgeS004G031082P00LogY : Rat := ((-9354271497 : Rat) / 128084681975)
theorem q11EdgeS004G031082P00LogK_exact : logRed q11EdgeS004G031082P00LogArgument = q11EdgeS004G031082P00LogK := by
  have hBridge1 : q11EdgeS004G031082P00LogArgument = N3.frac (140953988919912955720578527904176947596021601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8562554015917886133380263523514264400461599 : Int) * 140953988919912955720578527904176947596021601 + (29587988772268144961422913765664604977763215 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P00LogArgument.num = (140953988919912955720578527904176947596021601 : Int) ∧ q11EdgeS004G031082P00LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (-8562554015917886133380263523514264400461599) (29587988772268144961422913765664604977763215) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 140953988919912955720578527904176947596021601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (140953988919912955720578527904176947596021601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 140953988919912955720578527904176947596021601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 40791084286778503195773189768040440025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40791084286778503195773189768040440025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40791084286778503195773189768040440025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163164337147114012783092759072161760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140953988919912955720578527904176947596021601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (140953988919912955720578527904176947596021601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P00LogArgument / pow2z (2 : Int)) = N3.frac (140953988919912955720578527904176947596021601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (163164337147114012783092759072161760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163164337147114012783092759072161760099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (140953988919912955720578527904176947596021601 : Int) * 3 ≤ (4 : Int) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229795381828717183970635452576116197611935197 rfl
  have hBridge42 : (q11EdgeS004G031082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (163164337147114012783092759072161760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163164337147114012783092759072161760099999999 rfl
  have hInt45 : (2 : Int) * 163164337147114012783092759072161760100000000 ≤ (140953988919912955720578527904176947596021601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96533292465510841595550065568207322588064803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 140953988919912955720578527904176947596021601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G031082P00LogDown_exact : rdn (q11EdgeS004G031082P00LogArgument / pow2z q11EdgeS004G031082P00LogK) = q11EdgeS004G031082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogArgument = N3.frac (140953988919912955720578527904176947596021601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163164337147114012783092759072161760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140953988919912955720578527904176947596021601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (140953988919912955720578527904176947596021601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P00LogArgument / pow2z q11EdgeS004G031082P00LogK) = N3.frac (140953988919912955720578527904176947596021601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163164337147114012783092759072161760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (949843283824 : Int) * 163164337147114012783092759072161760100000000 ≤ (140953988919912955720578527904176947596021601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72720358145968532456839804933061954767589376 rfl
  have hInt18 : (140953988919912955720578527904176947596021601 : Int) * 1099511627776 < ((949843283824 : Int)+1) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90443979001145480326252954139099805332410623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P00LogArgument / pow2z q11EdgeS004G031082P00LogK)) = N3.frac (949843283824) 1099511627776 := root129_rdn_cert (949843283824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P00LogDown = N3.frac (59365205239) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (949843283824 : Int) * 68719476736 = (59365205239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P00LogArgument / pow2z q11EdgeS004G031082P00LogK)) = q11EdgeS004G031082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P00LogUp_exact : rup (q11EdgeS004G031082P00LogArgument / pow2z q11EdgeS004G031082P00LogK) = q11EdgeS004G031082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogArgument = N3.frac (140953988919912955720578527904176947596021601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163164337147114012783092759072161760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140953988919912955720578527904176947596021601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (140953988919912955720578527904176947596021601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P00LogArgument / pow2z q11EdgeS004G031082P00LogK) = N3.frac (140953988919912955720578527904176947596021601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163164337147114012783092759072161760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((949843283825 : Int)-1) * 163164337147114012783092759072161760100000000 < (140953988919912955720578527904176947596021601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72720358145968532456839804933061954767589375 rfl
  have hInt18 : (140953988919912955720578527904176947596021601 : Int) * 1099511627776 ≤ (949843283825 : Int) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90443979001145480326252954139099805332410624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P00LogArgument / pow2z q11EdgeS004G031082P00LogK)) = N3.frac (949843283825) 1099511627776 := root129_rup_cert (949843283825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P00LogUp = N3.frac (949843283825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (949843283825 : Int) * 1099511627776 = (949843283825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P00LogArgument / pow2z q11EdgeS004G031082P00LogK)) = q11EdgeS004G031082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P00LogY_exact : logCoordinate q11EdgeS004G031082P00LogDown = q11EdgeS004G031082P00LogY := by
  have hBridge1 : q11EdgeS004G031082P00LogDown = N3.frac (59365205239) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((59365205239 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-9354271497 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P00LogDown - (1 : Rat)) = N3.frac (-9354271497) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((59365205239 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (128084681975 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P00LogDown + (1 : Rat)) = N3.frac (128084681975) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9354271497 : Int) * 68719476736 * (128084681975 : Int) = (-9354271497 : Int) * 68719476736 * (128084681975 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P00LogDown - (1 : Rat)) / (q11EdgeS004G031082P00LogDown + (1 : Rat))) = N3.frac (-9354271497) (128084681975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P00LogDown = ((q11EdgeS004G031082P00LogDown - (1 : Rat)) / (q11EdgeS004G031082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P00LogDown = N3.frac (-9354271497) (128084681975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt23 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9354271497 : Int) * 128084681975 = (-9354271497 : Int) * 128084681975 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P00LogDown = q11EdgeS004G031082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P00LogH0 : Rat := ((91671974433397897978926344325443049094563920625808614683639598324772332170497416829851176163501544102479871781468 : Rat) / 91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125)
def q11EdgeS004G031082P00LogH1 : Rat := ((5595787174503298384158418012121163763392162764140669179379491084522642352746387233489428781 : Rat) / 16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375)
def q11EdgeS004G031082P00LogH2 : Rat := ((68259353035914998638994897115529254584451445429180627824169784021728 : Rat) / 339996065180167223395798597654620975870139932394921595055839111328125)
def q11EdgeS004G031082P00LogH3 : Rat := ((2972947188122971818023802771951588986323516567 : Rat) / 20724282436204926246210101385019895422905078125)
def q11EdgeS004G031082P00LogH4 : Rat := ((181250064880162068495956 : Rat) / 1624162889907052100161875)
def q11EdgeS004G031082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P00LogP1 : Rat := ((87502395239586621009 : Rat) / 16405685756636889900625)
def q11EdgeS004G031082P00LogP2 : Rat := ((7656669172664831353891382076510200178081 : Rat) / 269146525145518522678053264740518122375390625)
def q11EdgeS004G031082P00LogP3 : Rat := ((669976892165276770999131033722390672427578775383616855903729 : Rat) / 4415533314028145758386994774735337348962856264869111624101806640625)
def q11EdgeS004G031082P00LogP4 : Rat := ((58624582819635953048280335492495038207850419449576500711273127174025884112842561 : Rat) / 72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625)
def q11EdgeS004G031082P00LogP5 : Rat := ((5129791416639664625650931673325679387631199586509758561182969588331060305995773031133359851991964049 : Rat) / 1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625)
def q11EdgeS004G031082P00LogP6 : Rat := ((448869036035442898734903500380048188164697082614452982572414905669369103128709494456311395012273819637412379321316105441 : Rat) / 19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625)
theorem q11EdgeS004G031082P00LogH6_exact : hsum (q11EdgeS004G031082P00LogY ^ 2) 6 0 = q11EdgeS004G031082P00LogH6 := by
  have hBridge1 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt2 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge6 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge8 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P00LogH5_exact : hsum (q11EdgeS004G031082P00LogY ^ 2) 5 1 = q11EdgeS004G031082P00LogH5 := by
  have hBridge1 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt2 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge6 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge8 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87502395239586621009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 16405685756636889900625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH6)) = q11EdgeS004G031082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 5 0 q11EdgeS004G031082P00LogH6 q11EdgeS004G031082P00LogH5 q11EdgeS004G031082P00LogH6_exact hBridge32
theorem q11EdgeS004G031082P00LogH4_exact : hsum (q11EdgeS004G031082P00LogY ^ 2) 4 2 = q11EdgeS004G031082P00LogH4 := by
  have hBridge1 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt2 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge6 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge8 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogH4 = N3.frac (181250064880162068495956) (1624162889907052100161875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180462543323005788906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87502395239586621009 : Int) * (1 : Int) * (180462543323005788906875 : Int) = (87502395239586621009 : Int) * 16405685756636889900625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH5) = N3.frac (87502395239586621009) (180462543323005788906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180462543323005788906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1624162889907052100161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180462543323005788906875 + (87502395239586621009 : Int) * 9) * (1624162889907052100161875 : Int) = (181250064880162068495956 : Int) * 9 * 180462543323005788906875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH5)) = N3.frac (181250064880162068495956) (1624162889907052100161875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1624162889907052100161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1624162889907052100161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181250064880162068495956 : Int) * 1624162889907052100161875 = (181250064880162068495956 : Int) * 1624162889907052100161875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH5)) = q11EdgeS004G031082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 4 1 q11EdgeS004G031082P00LogH5 q11EdgeS004G031082P00LogH4 q11EdgeS004G031082P00LogH5_exact hBridge32
theorem q11EdgeS004G031082P00LogH3_exact : hsum (q11EdgeS004G031082P00LogY ^ 2) 3 3 = q11EdgeS004G031082P00LogH3 := by
  have hBridge1 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt2 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge6 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge8 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogH3 = N3.frac (2972947188122971818023802771951588986323516567) (20724282436204926246210101385019895422905078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P00LogH4 = N3.frac (181250064880162068495956) (1624162889907052100161875) := rfl
  have hInt19 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1624162889907052100161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2960611776600703749458585912145699346129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87502395239586621009 : Int) * (181250064880162068495956 : Int) * (2960611776600703749458585912145699346129296875 : Int) = (1762201646038295509316694257984234313459956 : Int) * 16405685756636889900625 * 1624162889907052100161875 := rfl
  have hBridge23 : ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH4) = N3.frac (1762201646038295509316694257984234313459956) (2960611776600703749458585912145699346129296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2960611776600703749458585912145699346129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20724282436204926246210101385019895422905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2960611776600703749458585912145699346129296875 + (1762201646038295509316694257984234313459956 : Int) * 7) * (20724282436204926246210101385019895422905078125 : Int) = (2972947188122971818023802771951588986323516567 : Int) * 7 * 2960611776600703749458585912145699346129296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH4)) = N3.frac (2972947188122971818023802771951588986323516567) (20724282436204926246210101385019895422905078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20724282436204926246210101385019895422905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20724282436204926246210101385019895422905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2972947188122971818023802771951588986323516567 : Int) * 20724282436204926246210101385019895422905078125 = (2972947188122971818023802771951588986323516567 : Int) * 20724282436204926246210101385019895422905078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH4)) = q11EdgeS004G031082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 3 2 q11EdgeS004G031082P00LogH4 q11EdgeS004G031082P00LogH3 q11EdgeS004G031082P00LogH4_exact hBridge32
theorem q11EdgeS004G031082P00LogH2_exact : hsum (q11EdgeS004G031082P00LogY ^ 2) 2 4 = q11EdgeS004G031082P00LogH2 := by
  have hBridge1 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt2 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge6 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge8 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogH2 = N3.frac (68259353035914998638994897115529254584451445429180627824169784021728) (339996065180167223395798597654620975870139932394921595055839111328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P00LogH3 = N3.frac (2972947188122971818023802771951588986323516567) (20724282436204926246210101385019895422905078125) := rfl
  have hInt19 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20724282436204926246210101385019895422905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339996065180167223395798597654620975870139932394921595055839111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87502395239586621009 : Int) * (2972947188122971818023802771951588986323516567 : Int) * (339996065180167223395798597654620975870139932394921595055839111328125 : Int) = (260139999881553959835177584605059410423458950196308813001961756103 : Int) * 16405685756636889900625 * 20724282436204926246210101385019895422905078125 := rfl
  have hBridge23 : ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH3) = N3.frac (260139999881553959835177584605059410423458950196308813001961756103) (339996065180167223395798597654620975870139932394921595055839111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339996065180167223395798597654620975870139932394921595055839111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339996065180167223395798597654620975870139932394921595055839111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 339996065180167223395798597654620975870139932394921595055839111328125 + (260139999881553959835177584605059410423458950196308813001961756103 : Int) * 5) * (339996065180167223395798597654620975870139932394921595055839111328125 : Int) = (68259353035914998638994897115529254584451445429180627824169784021728 : Int) * 5 * 339996065180167223395798597654620975870139932394921595055839111328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH3)) = N3.frac (68259353035914998638994897115529254584451445429180627824169784021728) (339996065180167223395798597654620975870139932394921595055839111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339996065180167223395798597654620975870139932394921595055839111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339996065180167223395798597654620975870139932394921595055839111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68259353035914998638994897115529254584451445429180627824169784021728 : Int) * 339996065180167223395798597654620975870139932394921595055839111328125 = (68259353035914998638994897115529254584451445429180627824169784021728 : Int) * 339996065180167223395798597654620975870139932394921595055839111328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH3)) = q11EdgeS004G031082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 2 3 q11EdgeS004G031082P00LogH3 q11EdgeS004G031082P00LogH2 q11EdgeS004G031082P00LogH3_exact hBridge32
theorem q11EdgeS004G031082P00LogH1_exact : hsum (q11EdgeS004G031082P00LogY ^ 2) 1 5 = q11EdgeS004G031082P00LogH1 := by
  have hBridge1 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt2 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge6 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge8 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogH1 = N3.frac (5595787174503298384158418012121163763392162764140669179379491084522642352746387233489428781) (16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P00LogH2 = N3.frac (68259353035914998638994897115529254584451445429180627824169784021728) (339996065180167223395798597654620975870139932394921595055839111328125) := rfl
  have hInt19 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339996065180167223395798597654620975870139932394921595055839111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5577868603838857050728010729416622695314340306012142123192225566273298417627257843017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87502395239586621009 : Int) * (68259353035914998638994897115529254584451445429180627824169784021728 : Int) * (5577868603838857050728010729416622695314340306012142123192225566273298417627257843017578125 : Int) = (5972856888147111143469094234847022692607486042842352062421839416447978373043130157283552 : Int) * 16405685756636889900625 * 339996065180167223395798597654620975870139932394921595055839111328125 := rfl
  have hBridge23 : ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH2) = N3.frac (5972856888147111143469094234847022692607486042842352062421839416447978373043130157283552) (5577868603838857050728010729416622695314340306012142123192225566273298417627257843017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5577868603838857050728010729416622695314340306012142123192225566273298417627257843017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5577868603838857050728010729416622695314340306012142123192225566273298417627257843017578125 + (5972856888147111143469094234847022692607486042842352062421839416447978373043130157283552 : Int) * 3) * (16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375 : Int) = (5595787174503298384158418012121163763392162764140669179379491084522642352746387233489428781 : Int) * 3 * 5577868603838857050728010729416622695314340306012142123192225566273298417627257843017578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH2)) = N3.frac (5595787174503298384158418012121163763392162764140669179379491084522642352746387233489428781) (16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5595787174503298384158418012121163763392162764140669179379491084522642352746387233489428781 : Int) * 16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375 = (5595787174503298384158418012121163763392162764140669179379491084522642352746387233489428781 : Int) * 16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH2)) = q11EdgeS004G031082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 1 4 q11EdgeS004G031082P00LogH2 q11EdgeS004G031082P00LogH1 q11EdgeS004G031082P00LogH2_exact hBridge32
theorem q11EdgeS004G031082P00LogH0_exact : hsum (q11EdgeS004G031082P00LogY ^ 2) 0 6 = q11EdgeS004G031082P00LogH0 := by
  have hBridge1 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt2 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge6 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge8 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P00LogH0 = N3.frac (91671974433397897978926344325443049094563920625808614683639598324772332170497416829851176163501544102479871781468) (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P00LogH1 = N3.frac (5595787174503298384158418012121163763392162764140669179379491084522642352746387233489428781) (16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375) := rfl
  have hInt19 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (87502395239586621009 : Int) * (5595787174503298384158418012121163763392162764140669179379491084522642352746387233489428781 : Int) * (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 : Int) = (163214927006665761679412111085848615057033332286663639503800815340173268616188136524816664641139420320447953343 : Int) * 16405685756636889900625 * 16733605811516571152184032188249868085943020918036426369576676698819895252881773529052734375 := rfl
  have hBridge23 : ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH1) = N3.frac (163214927006665761679412111085848615057033332286663639503800815340173268616188136524816664641139420320447953343) (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 + (163214927006665761679412111085848615057033332286663639503800815340173268616188136524816664641139420320447953343 : Int) * 1) * (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 : Int) = (91671974433397897978926344325443049094563920625808614683639598324772332170497416829851176163501544102479871781468 : Int) * 1 * 91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH1)) = N3.frac (91671974433397897978926344325443049094563920625808614683639598324772332170497416829851176163501544102479871781468) (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91671974433397897978926344325443049094563920625808614683639598324772332170497416829851176163501544102479871781468 : Int) * 91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 = (91671974433397897978926344325443049094563920625808614683639598324772332170497416829851176163501544102479871781468 : Int) * 91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P00LogY ^ 2) * q11EdgeS004G031082P00LogH1)) = q11EdgeS004G031082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 0 5 q11EdgeS004G031082P00LogH1 q11EdgeS004G031082P00LogH0 q11EdgeS004G031082P00LogH1_exact hBridge32
theorem q11EdgeS004G031082P00LogP0_exact : (q11EdgeS004G031082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P00LogP0 := by
  have hBridge1 : q11EdgeS004G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P00LogP1_exact : (q11EdgeS004G031082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P00LogP1 := by
  have hBridge1 : q11EdgeS004G031082P00LogP1 = N3.frac (87502395239586621009) (16405685756636889900625) := rfl
  have hBridge2 : q11EdgeS004G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt4 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge8 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge10 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (87502395239586621009 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 1 * 16405685756636889900625 := rfl
  have hBridge15 : (q11EdgeS004G031082P00LogP0 * (q11EdgeS004G031082P00LogY ^ 2)) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87502395239586621009 : Int) * 16405685756636889900625 = (87502395239586621009 : Int) * 16405685756636889900625 := rfl
  have hBridge19 : (q11EdgeS004G031082P00LogP0 * (q11EdgeS004G031082P00LogY ^ 2)) = q11EdgeS004G031082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 0 q11EdgeS004G031082P00LogP0 q11EdgeS004G031082P00LogP1 q11EdgeS004G031082P00LogP0_exact hBridge19
theorem q11EdgeS004G031082P00LogP2_exact : (q11EdgeS004G031082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P00LogP2 := by
  have hBridge1 : q11EdgeS004G031082P00LogP2 = N3.frac (7656669172664831353891382076510200178081) (269146525145518522678053264740518122375390625) := rfl
  have hBridge2 : q11EdgeS004G031082P00LogP1 = N3.frac (87502395239586621009) (16405685756636889900625) := rfl
  have hBridge3 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt4 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge8 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge10 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge9.trans hBridge8
  have hInt11 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (269146525145518522678053264740518122375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87502395239586621009 : Int) * (87502395239586621009 : Int) * (269146525145518522678053264740518122375390625 : Int) = (7656669172664831353891382076510200178081 : Int) * 16405685756636889900625 * 16405685756636889900625 := rfl
  have hBridge15 : (q11EdgeS004G031082P00LogP1 * (q11EdgeS004G031082P00LogY ^ 2)) = N3.frac (7656669172664831353891382076510200178081) (269146525145518522678053264740518122375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (269146525145518522678053264740518122375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (269146525145518522678053264740518122375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7656669172664831353891382076510200178081 : Int) * 269146525145518522678053264740518122375390625 = (7656669172664831353891382076510200178081 : Int) * 269146525145518522678053264740518122375390625 := rfl
  have hBridge19 : (q11EdgeS004G031082P00LogP1 * (q11EdgeS004G031082P00LogY ^ 2)) = q11EdgeS004G031082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 1 q11EdgeS004G031082P00LogP1 q11EdgeS004G031082P00LogP2 q11EdgeS004G031082P00LogP1_exact hBridge19
theorem q11EdgeS004G031082P00LogP3_exact : (q11EdgeS004G031082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P00LogP3 := by
  have hBridge1 : q11EdgeS004G031082P00LogP3 = N3.frac (669976892165276770999131033722390672427578775383616855903729) (4415533314028145758386994774735337348962856264869111624101806640625) := rfl
  have hBridge2 : q11EdgeS004G031082P00LogP2 = N3.frac (7656669172664831353891382076510200178081) (269146525145518522678053264740518122375390625) := rfl
  have hBridge3 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt4 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge8 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge10 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge9.trans hBridge8
  have hInt11 : (269146525145518522678053264740518122375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4415533314028145758386994774735337348962856264869111624101806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7656669172664831353891382076510200178081 : Int) * (87502395239586621009 : Int) * (4415533314028145758386994774735337348962856264869111624101806640625 : Int) = (669976892165276770999131033722390672427578775383616855903729 : Int) * 269146525145518522678053264740518122375390625 * 16405685756636889900625 := rfl
  have hBridge15 : (q11EdgeS004G031082P00LogP2 * (q11EdgeS004G031082P00LogY ^ 2)) = N3.frac (669976892165276770999131033722390672427578775383616855903729) (4415533314028145758386994774735337348962856264869111624101806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4415533314028145758386994774735337348962856264869111624101806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4415533314028145758386994774735337348962856264869111624101806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (669976892165276770999131033722390672427578775383616855903729 : Int) * 4415533314028145758386994774735337348962856264869111624101806640625 = (669976892165276770999131033722390672427578775383616855903729 : Int) * 4415533314028145758386994774735337348962856264869111624101806640625 := rfl
  have hBridge19 : (q11EdgeS004G031082P00LogP2 * (q11EdgeS004G031082P00LogY ^ 2)) = q11EdgeS004G031082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 2 q11EdgeS004G031082P00LogP2 q11EdgeS004G031082P00LogP3 q11EdgeS004G031082P00LogP2_exact hBridge19
theorem q11EdgeS004G031082P00LogP4_exact : (q11EdgeS004G031082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P00LogP4 := by
  have hBridge1 : q11EdgeS004G031082P00LogP4 = N3.frac (58624582819635953048280335492495038207850419449576500711273127174025884112842561) (72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625) := rfl
  have hBridge2 : q11EdgeS004G031082P00LogP3 = N3.frac (669976892165276770999131033722390672427578775383616855903729) (4415533314028145758386994774735337348962856264869111624101806640625) := rfl
  have hBridge3 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt4 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge8 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge10 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge9.trans hBridge8
  have hInt11 : (4415533314028145758386994774735337348962856264869111624101806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (669976892165276770999131033722390672427578775383616855903729 : Int) * (87502395239586621009 : Int) * (72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625 : Int) = (58624582819635953048280335492495038207850419449576500711273127174025884112842561 : Int) * 4415533314028145758386994774735337348962856264869111624101806640625 * 16405685756636889900625 := rfl
  have hBridge15 : (q11EdgeS004G031082P00LogP3 * (q11EdgeS004G031082P00LogY ^ 2)) = N3.frac (58624582819635953048280335492495038207850419449576500711273127174025884112842561) (72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58624582819635953048280335492495038207850419449576500711273127174025884112842561 : Int) * 72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625 = (58624582819635953048280335492495038207850419449576500711273127174025884112842561 : Int) * 72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625 := rfl
  have hBridge19 : (q11EdgeS004G031082P00LogP3 * (q11EdgeS004G031082P00LogY ^ 2)) = q11EdgeS004G031082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 3 q11EdgeS004G031082P00LogP3 q11EdgeS004G031082P00LogP4 q11EdgeS004G031082P00LogP3_exact hBridge19
theorem q11EdgeS004G031082P00LogP5_exact : (q11EdgeS004G031082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P00LogP5 := by
  have hBridge1 : q11EdgeS004G031082P00LogP5 = N3.frac (5129791416639664625650931673325679387631199586509758561182969588331060305995773031133359851991964049) (1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625) := rfl
  have hBridge2 : q11EdgeS004G031082P00LogP4 = N3.frac (58624582819635953048280335492495038207850419449576500711273127174025884112842561) (72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625) := rfl
  have hBridge3 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt4 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge8 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge10 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge9.trans hBridge8
  have hInt11 : (72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58624582819635953048280335492495038207850419449576500711273127174025884112842561 : Int) * (87502395239586621009 : Int) * (1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625 : Int) = (5129791416639664625650931673325679387631199586509758561182969588331060305995773031133359851991964049 : Int) * 72439851997907234425039100382034060978108315662495352249249682678874005423730621337890625 * 16405685756636889900625 := rfl
  have hBridge15 : (q11EdgeS004G031082P00LogP4 * (q11EdgeS004G031082P00LogY ^ 2)) = N3.frac (5129791416639664625650931673325679387631199586509758561182969588331060305995773031133359851991964049) (1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5129791416639664625650931673325679387631199586509758561182969588331060305995773031133359851991964049 : Int) * 1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625 = (5129791416639664625650931673325679387631199586509758561182969588331060305995773031133359851991964049 : Int) * 1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625 := rfl
  have hBridge19 : (q11EdgeS004G031082P00LogP4 * (q11EdgeS004G031082P00LogY ^ 2)) = q11EdgeS004G031082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 4 q11EdgeS004G031082P00LogP4 q11EdgeS004G031082P00LogP5 q11EdgeS004G031082P00LogP4_exact hBridge19
theorem q11EdgeS004G031082P00LogP6_exact : (q11EdgeS004G031082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P00LogP6 := by
  have hBridge1 : q11EdgeS004G031082P00LogP6 = N3.frac (448869036035442898734903500380048188164697082614452982572414905669369103128709494456311395012273819637412379321316105441) (19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625) := rfl
  have hBridge2 : q11EdgeS004G031082P00LogP5 = N3.frac (5129791416639664625650931673325679387631199586509758561182969588331060305995773031133359851991964049) (1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625) := rfl
  have hBridge3 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hInt4 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge8 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge10 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge9.trans hBridge8
  have hInt11 : (1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5129791416639664625650931673325679387631199586509758561182969588331060305995773031133359851991964049 : Int) * (87502395239586621009 : Int) * (19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625 : Int) = (448869036035442898734903500380048188164697082614452982572414905669369103128709494456311395012273819637412379321316105441 : Int) * 1188425448134951067756453665121522084149440094721064299274490876745872193530925047965277396089096164703369140625 * 16405685756636889900625 := rfl
  have hBridge15 : (q11EdgeS004G031082P00LogP5 * (q11EdgeS004G031082P00LogY ^ 2)) = N3.frac (448869036035442898734903500380048188164697082614452982572414905669369103128709494456311395012273819637412379321316105441) (19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448869036035442898734903500380048188164697082614452982572414905669369103128709494456311395012273819637412379321316105441 : Int) * 19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625 = (448869036035442898734903500380048188164697082614452982572414905669369103128709494456311395012273819637412379321316105441 : Int) * 19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625 := rfl
  have hBridge19 : (q11EdgeS004G031082P00LogP5 * (q11EdgeS004G031082P00LogY ^ 2)) = q11EdgeS004G031082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00LogY ^ 2) 5 q11EdgeS004G031082P00LogP5 q11EdgeS004G031082P00LogP6 q11EdgeS004G031082P00LogP5_exact hBridge19
def q11EdgeS004G031082P00LogPositive : QI := ⟨((1363361413587 : Rat) / 1099511627776), ((1363361413589 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082P00LogPositive_exact : logPos q11EdgeS004G031082P00LogArgument q11EdgeS004G031082P00LogK = q11EdgeS004G031082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P00LogArgument q11EdgeS004G031082P00LogK q11EdgeS004G031082P00LogDown q11EdgeS004G031082P00LogUp q11EdgeS004G031082P00LogY q11EdgeS004G031082P00LogH0 q11EdgeS004G031082P00LogP6 q11EdgeS004G031082P00LogPositive
    q11EdgeS004G031082P00LogDown_exact q11EdgeS004G031082P00LogUp_exact q11EdgeS004G031082P00LogY_exact q11EdgeS004G031082P00LogH0_exact q11EdgeS004G031082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P00LogDown = N3.frac (59365205239) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G031082P00LogUp = N3.frac (949843283825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P00LogY = N3.frac (-9354271497) (128084681975) := rfl
  have hBridge7 : q11EdgeS004G031082P00LogH0 = N3.frac (91671974433397897978926344325443049094563920625808614683639598324772332170497416829851176163501544102479871781468) (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125) := rfl
  have hBridge8 : q11EdgeS004G031082P00LogP6 = N3.frac (448869036035442898734903500380048188164697082614452982572414905669369103128709494456311395012273819637412379321316105441) (19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (59365205239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59365205238 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (128084681975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128084681974 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9354271497 : Int) * 1 < (0 : Int) * 128084681975 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9354271496 rfl
  have hBridge16 : q11EdgeS004G031082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082P00LogY) = N3.frac (9354271497) (128084681975) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9354271497) (128084681975))
  have hInt18 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9354271497 : Int) * (91671974433397897978926344325443049094563920625808614683639598324772332170497416829851176163501544102479871781468 : Int) * (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 : Int) = (-857524537516046681923984609385899606042050940354571926912225566829946775836700130563604955938168305713315911621600725217596 : Int) * 128084681975 * 91508759506391232217246932214357200479506887293521951044135797509432158901881228693326359498860404682159423828125 := rfl
  have hBridge22 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0) = N3.frac (-857524537516046681923984609385899606042050940354571926912225566829946775836700130563604955938168305713315911621600725217596) (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-857524537516046681923984609385899606042050940354571926912225566829946775836700130563604955938168305713315911621600725217596 : Int) * (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 : Int) = (-1715049075032093363847969218771799212084101880709143853824451133659893551673400261127209911876336611426631823243201450435192 : Int) * 1 * 11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) = N3.frac (-1715049075032093363847969218771799212084101880709143853824451133659893551673400261127209911876336611426631823243201450435192) (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2497258648168866849054691898662765371464872468128955926336233262800428120912827664550889946224761554792612472505555146192955134809017181396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9354271497 : Int) * (448869036035442898734903500380048188164697082614452982572414905669369103128709494456311395012273819637412379321316105441 : Int) * (2497258648168866849054691898662765371464872468128955926336233262800428120912827664550889946224761554792612472505555146192955134809017181396484375 : Int) = (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177 : Int) * 128084681975 * 19496934447292379663611932848090794281451565966063335157343925339440872831294920069624429781270583935434036295545520842075347900390625 := rfl
  have hBridge32 : ((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) = N3.frac (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177) (2497258648168866849054691898662765371464872468128955926336233262800428120912827664550889946224761554792612472505555146192955134809017181396484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (128084681975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9354271497 : Int) * (-9354271497 : Int) * (16405685756636889900625 : Int) = (87502395239586621009 : Int) * 128084681975 * 128084681975 := rfl
  have hBridge37 : (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) = N3.frac (87502395239586621009) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082P00LogY ^ 2) = (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogY) := pow_two q11EdgeS004G031082P00LogY
  have hBridge39 : (q11EdgeS004G031082P00LogY ^ 2) = N3.frac (87502395239586621009) (16405685756636889900625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 16405685756636889900625 - (87502395239586621009 : Int) * 1) * (16405685756636889900625 : Int) = (16318183361397303279616 : Int) * 1 * 16405685756636889900625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2)) = N3.frac (16318183361397303279616) (16405685756636889900625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2497258648168866849054691898662765371464872468128955926336233262800428120912827664550889946224761554792612472505555146192955134809017181396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16405685756636889900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2483939112704819106665970597178918307867517557358307925424443712784368374538165609366274844901295444134207086710427406172160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16318183361397303279616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177 : Int) * 16405685756636889900625 * (2483939112704819106665970597178918307867517557358307925424443712784368374538165609366274844901295444134207086710427406172160000000000000000000000 : Int) = (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177 : Int) * 2497258648168866849054691898662765371464872468128955926336233262800428120912827664550889946224761554792612472505555146192955134809017181396484375 * (16318183361397303279616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))) = N3.frac (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177) (2483939112704819106665970597178918307867517557358307925424443712784368374538165609366274844901295444134207086710427406172160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2483939112704819106665970597178918307867517557358307925424443712784368374538165609366274844901295444134207086710427406172160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177 : Int) * (1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000 : Int) = (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177 : Int) * 1 * 2483939112704819106665970597178918307867517557358307925424443712784368374538165609366274844901295444134207086710427406172160000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2)))) = N3.frac (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177) (1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G031082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G031082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G031082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((949843283825 : Int) * 68719476736 - (59365205239 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G031082P00LogUp - q11EdgeS004G031082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (949843283824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (59365205239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (949843283824 : Int) = (1 : Int) * 1099511627776 * (59365205239 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082P00LogUp - q11EdgeS004G031082P00LogDown) / q11EdgeS004G031082P00LogDown) = N3.frac (1) (949843283824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19126331167827107121327973598277670970579885191658971025768216588439636483943875192120316305739974919833394567670291027525632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1715049075032093363847969218771799212084101880709143853824451133659893551673400261127209911876336611426631823243201450435192 : Int) * 1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000 - (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177 : Int) * 11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875) * (19126331167827107121327973598277670970579885191658971025768216588439636483943875192120316305739974919833394567670291027525632000000000000000000000 : Int) = (-2798648528016918771495085771355881917153974285533965800152706823366381478956982510678291905546576711397321119589092981788788078934882853617158353 : Int) * 11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 * 1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) = N3.frac (-2798648528016918771495085771355881917153974285533965800152706823366381478956982510678291905546576711397321119589092981788788078934882853617158353) (19126331167827107121327973598277670970579885191658971025768216588439636483943875192120316305739974919833394567670291027525632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19126331167827107121327973598277670970579885191658971025768216588439636483943875192120316305739974919833394567670291027525632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3825266233565421424265594719655534194115977038331794205153643317687927296788775038424063261147994983966678913534058205505126400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2798648528016918771495085771355881917153974285533965800152706823366381478956982510678291905546576711397321119589092981788788078934882853617158353 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19126331167827107121327973598277670970579885191658971025768216588439636483943875192120316305739974919833394567670291027525632000000000000000000000) * (3825266233565421424265594719655534194115977038331794205153643317687927296788775038424063261147994983966678913534058205505126400000000000000000000 : Int) = (4743215303770682426695928128677870347229408228983465962278564851516234322932170203431985864868893562945625433698145918359155285318638978931958947 : Int) * 19126331167827107121327973598277670970579885191658971025768216588439636483943875192120316305739974919833394567670291027525632000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) + ((q11EdgeS004G031082P00LogK : Rat) * L2.lo)) = N3.frac (4743215303770682426695928128677870347229408228983465962278564851516234322932170203431985864868893562945625433698145918359155285318638978931958947) (3825266233565421424265594719655534194115977038331794205153643317687927296788775038424063261147994983966678913534058205505126400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1715049075032093363847969218771799212084101880709143853824451133659893551673400261127209911876336611426631823243201450435192 : Int) * 1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000 + (4198842829672209389406965172650613434035518661539431775123778490560923107369340746385953194119620956193565494720339449653792915177 : Int) * 11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875) * (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Int) = (-13993242640083947235679659336533440913133283233200987530889657044338538332897366171232924649257940120194711176318211099857753462399167583976854507 : Int) * 11720870359302878958474447422720324552468957163812927577169652812708615135785122406406951561296055308634190757274627685546875 * 1241969556352409553332985298589459153933758778679153962712221856392184187269082804683137422450647722067103543355213703086080000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) = N3.frac (-13993242640083947235679659336533440913133283233200987530889657044338538332897366171232924649257940120194711176318211099857753462399167583976854507) (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (949843283824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13993242640083947235679659336533440913133283233200987530889657044338538332897366171232924649257940120194711176318211099857753462399167583976854507 : Int) * 949843283824 + (1 : Int) * 95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000) * (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Int) = (-13993242639983265725931936067562852325668772670586267516742054167126617982748850340861629249220190764549065782469429028397913462399167583976854507 : Int) * 95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 * 949843283824 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) + ((q11EdgeS004G031082P00LogUp - q11EdgeS004G031082P00LogDown) / q11EdgeS004G031082P00LogDown)) = N3.frac (-13993242639983265725931936067562852325668772670586267516742054167126617982748850340861629249220190764549065782469429028397913462399167583976854507) (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13993242639983265725931936067562852325668772670586267516742054167126617982748850340861629249220190764549065782469429028397913462399167583976854507 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000) * (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Int) = (118580382594368388799132959317841587012049584217652987250691400089527737195597999464213873265074470617999378820987083588723243010917924067683167253 : Int) * 95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) + ((q11EdgeS004G031082P00LogUp - q11EdgeS004G031082P00LogDown) / q11EdgeS004G031082P00LogDown)) + ((q11EdgeS004G031082P00LogK : Rat) * L2.hi)) = N3.frac (118580382594368388799132959317841587012049584217652987250691400089527737195597999464213873265074470617999378820987083588723243010917924067683167253) (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3825266233565421424265594719655534194115977038331794205153643317687927296788775038424063261147994983966678913534058205505126400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1363361413587 : Int) * 3825266233565421424265594719655534194115977038331794205153643317687927296788775038424063261147994983966678913534058205505126400000000000000000000 ≤ (4743215303770682426695928128677870347229408228983465962278564851516234322932170203431985864868893562945625433698145918359155285318638978931958947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 565085572681653834898739633715660745151370110948819717585462222963683471816711511176756470836173922295441202039556673938061758360751764376911872 rfl
  have hInt115 : (4743215303770682426695928128677870347229408228983465962278564851516234322932170203431985864868893562945625433698145918359155285318638978931958947 : Int) * 1099511627776 < ((1363361413587 : Int)+1) * 3825266233565421424265594719655534194115977038331794205153643317687927296788775038424063261147994983966678913534058205505126400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3260180660883767589366855085939873448964606927382974487568181094724243824972063527247306790311821061671237711494501531567064641639248235623088127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) + ((q11EdgeS004G031082P00LogK : Rat) * L2.lo))) = N3.frac (1363361413587) 1099511627776 := root129_rdn_cert (1363361413587 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1363361413589 : Int)-1) * 95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 < (118580382594368388799132959317841587012049584217652987250691400089527737195597999464213873265074470617999378820987083588723243010917924067683167253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29906942541088453435048211595057294281020263752225585597046375240998956707974066047108093739362715882727491714575333384543951593086423381288419327 rfl
  have hInt119 : (118580382594368388799132959317841587012049584217652987250691400089527737195597999464213873265074470617999378820987083588723243010917924067683167253 : Int) * 1099511627776 ≤ (1363361413589 : Int) * 95631655839135535606639867991388354852899425958294855128841082942198182419719375960601581528699874599166972838351455137628160000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65724713298047082171591656396331060571879162206069269531794707701199225711745309913493487789337158716439481123776121753084208406913576618711580672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) + ((q11EdgeS004G031082P00LogUp - q11EdgeS004G031082P00LogDown) / q11EdgeS004G031082P00LogDown)) + ((q11EdgeS004G031082P00LogK : Rat) * L2.hi))) = N3.frac (1363361413589) 1099511627776 := root129_rup_cert (1363361413589 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082P00LogPositive.lo = N3.frac (1363361413587) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G031082P00LogPositive.hi = N3.frac (1363361413589) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1363361413587 : Int) * 1099511627776 = (1363361413587 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) + ((q11EdgeS004G031082P00LogK : Rat) * L2.lo))) = q11EdgeS004G031082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1363361413589 : Int) * 1099511627776 = (1363361413589 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082P00LogY * q11EdgeS004G031082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P00LogY) * q11EdgeS004G031082P00LogP6) / ((1 : Rat) - (q11EdgeS004G031082P00LogY ^ 2))))) + ((q11EdgeS004G031082P00LogUp - q11EdgeS004G031082P00LogDown) / q11EdgeS004G031082P00LogDown)) + ((q11EdgeS004G031082P00LogK : Rat) * L2.hi))) = q11EdgeS004G031082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082P00LogValue : QI := ⟨((1363361413587 : Rat) / 1099511627776), ((1363361413589 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082P00LogValue_exact : logI q11EdgeS004G031082P00LogArgument = q11EdgeS004G031082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P00LogArgument q11EdgeS004G031082P00LogK q11EdgeS004G031082P00LogPositive q11EdgeS004G031082P00LogValue q11EdgeS004G031082P00LogK_exact q11EdgeS004G031082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P00LogArgument = N3.frac (140953988919912955720578527904176947596021601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (140953988919912955720578527904176947596021601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140953988919912955720578527904176947596021600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P00LogPositive.lo = N3.frac (1363361413587) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082P00LogPositive.hi = N3.frac (1363361413589) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G031082P00LogValue.lo = N3.frac (1363361413587) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082P00LogValue.hi = N3.frac (1363361413589) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1363361413587 : Int) * 1099511627776 = (1363361413587 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082P00LogPositive.lo = q11EdgeS004G031082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1363361413589 : Int) * 1099511627776 = (1363361413589 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G031082P00LogPositive.hi = q11EdgeS004G031082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P00AtanMagnitude : Rat := ((10227006711469332409551 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082P00AtanReduced : Rat := ((6030117962650000000000 : Rat) / 10227006711469332409551)
def q11EdgeS004G031082P00AtanRatio : Rat := ((1833229213830667590449 : Rat) / 26484131385588664819102)
def q11EdgeS004G031082P00AtanDown : Rat := ((19027024217 : Rat) / 274877906944)
def q11EdgeS004G031082P00AtanUp : Rat := ((76108096869 : Rat) / 1099511627776)
def q11EdgeS004G031082P00AtanIndex : Nat := 2
theorem q11EdgeS004G031082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P00AtanArgument = q11EdgeS004G031082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P00AtanArgument = N3.frac (10227006711469332409551) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (10227006711469332409551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10227006711469332409551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P00AtanMagnitude = N3.frac (10227006711469332409551) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10227006711469332409551 : Int) * 6030117962650000000000 = (10227006711469332409551 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P00AtanArgument = q11EdgeS004G031082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P00AtanMagnitude = q11EdgeS004G031082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P00AtanMagnitude = N3.frac (10227006711469332409551) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (10227006711469332409551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4196888748819332409550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (10227006711469332409551 : Int) = (6030117962650000000000 : Int) * 1 * (10227006711469332409551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082P00AtanMagnitude) = N3.frac (6030117962650000000000) (10227006711469332409551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082P00AtanReduced = N3.frac (6030117962650000000000) (10227006711469332409551) := rfl
  have hInt14 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 10227006711469332409551 = (6030117962650000000000 : Int) * 10227006711469332409551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082P00AtanMagnitude) = q11EdgeS004G031082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082P00AtanIndex_exact : atIdx q11EdgeS004G031082P00AtanReduced = q11EdgeS004G031082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P00AtanReduced = N3.frac (6030117962650000000000) (10227006711469332409551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10227006711469332409551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10227006711469332409550 rfl
  have hInt12 : (1 : Int) * 10227006711469332409551 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38013936989730667590449 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (10227006711469332409551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10227006711469332409550 rfl
  have hInt24 : (3 : Int) * 10227006711469332409551 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17559923566792002771347 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10227006711469332409551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10227006711469332409550 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (6030117962650000000000 : Int) * 8 < (5 : Int) * 10227006711469332409551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2894089856146662047754 rfl
  have hBridge37 : q11EdgeS004G031082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G031082P00AtanIndex]
theorem q11EdgeS004G031082P00AtanRatio_exact : (q11EdgeS004G031082P00AtanReduced - (q11EdgeS004G031082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P00AtanReduced * ((q11EdgeS004G031082P00AtanIndex : Rat) / 4)) = q11EdgeS004G031082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P00AtanReduced = N3.frac (6030117962650000000000) (10227006711469332409551) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G031082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G031082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20454013422938664819102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 2 - (1 : Int) * 10227006711469332409551) * (20454013422938664819102 : Int) = (1833229213830667590449 : Int) * 10227006711469332409551 * 2 := rfl
  have hBridge16 : (q11EdgeS004G031082P00AtanReduced - ((q11EdgeS004G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1833229213830667590449) (20454013422938664819102) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (1 : Int) * (10227006711469332409551 : Int) = (3015058981325000000000 : Int) * 10227006711469332409551 * 2 := rfl
  have hBridge22 : (q11EdgeS004G031082P00AtanReduced * ((q11EdgeS004G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3015058981325000000000) (10227006711469332409551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10227006711469332409551 + (3015058981325000000000 : Int) * 1) * (10227006711469332409551 : Int) = (13242065692794332409551 : Int) * 1 * 10227006711469332409551 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P00AtanReduced * ((q11EdgeS004G031082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13242065692794332409551) (10227006711469332409551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20454013422938664819102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10227006711469332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26484131385588664819102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13242065692794332409551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1833229213830667590449 : Int) * 10227006711469332409551 * (26484131385588664819102 : Int) = (1833229213830667590449 : Int) * 20454013422938664819102 * (13242065692794332409551 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P00AtanReduced - ((q11EdgeS004G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P00AtanReduced * ((q11EdgeS004G031082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1833229213830667590449) (26484131385588664819102) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P00AtanRatio = N3.frac (1833229213830667590449) (26484131385588664819102) := rfl
  have hInt35 : (26484131385588664819102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (26484131385588664819102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1833229213830667590449 : Int) * 26484131385588664819102 = (1833229213830667590449 : Int) * 26484131385588664819102 := rfl
  have hBridge38 : ((q11EdgeS004G031082P00AtanReduced - ((q11EdgeS004G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P00AtanReduced * ((q11EdgeS004G031082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P00AtanDown_exact : rdn q11EdgeS004G031082P00AtanRatio = q11EdgeS004G031082P00AtanDown := by
  have hBridge1 : q11EdgeS004G031082P00AtanRatio = N3.frac (1833229213830667590449) (26484131385588664819102) := rfl
  have hInt2 : 0 < (26484131385588664819102 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76108096868 : Int) * 26484131385588664819102 ≤ (1833229213830667590449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26252933548348987938888 rfl
  have hInt4 : (1833229213830667590449 : Int) * 1099511627776 < ((76108096868 : Int)+1) * 26484131385588664819102 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231197837239676880213 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P00AtanRatio) = N3.frac (76108096868) 1099511627776 := root129_rdn_cert (76108096868 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76108096868 : Int) * 274877906944 = (19027024217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P00AtanRatio) = q11EdgeS004G031082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P00AtanUp_exact : rup q11EdgeS004G031082P00AtanRatio = q11EdgeS004G031082P00AtanUp := by
  have hBridge1 : q11EdgeS004G031082P00AtanRatio = N3.frac (1833229213830667590449) (26484131385588664819102) := rfl
  have hInt2 : 0 < (26484131385588664819102 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76108096869 : Int)-1) * 26484131385588664819102 < (1833229213830667590449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26252933548348987938887 rfl
  have hInt4 : (1833229213830667590449 : Int) * 1099511627776 ≤ (76108096869 : Int) * 26484131385588664819102 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231197837239676880214 rfl
  have hBridge5 : (rup q11EdgeS004G031082P00AtanRatio) = N3.frac (76108096869) 1099511627776 := root129_rup_cert (76108096869 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P00AtanUp = N3.frac (76108096869) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76108096869 : Int) * 1099511627776 = (76108096869 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P00AtanRatio) = q11EdgeS004G031082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P00AtanH0 : Rat := ((8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G031082P00AtanH1 : Rat := ((37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G031082P00AtanH2 : Rat := ((297912614126852532540660397041144990033253016710047822044200778018564053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G031082P00AtanH3 : Rat := ((563092082581614542470511715773266464537566369119 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G031082P00AtanH4 : Rat := ((827878252130068817442695 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G031082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P00AtanP1 : Rat := ((362027650554304463089 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G031082P00AtanP2 : Rat := ((131064019765869584620498259500384563421921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G031082P00AtanP3 : Rat := ((47448799148040687033241550306275137147933676932261588477973969 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G031082P00AtanP4 : Rat := ((17177777277188253167002403992025209992859954819941087619666837182024479589063330241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G031082P00AtanP5 : Rat := ((6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G031082P00AtanP6 : Rat := ((2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G031082P00AtanH6_exact : hsum (-q11EdgeS004G031082P00AtanDown ^ 2) 6 0 = q11EdgeS004G031082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge8 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (-362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P00AtanH5_exact : hsum (-q11EdgeS004G031082P00AtanDown ^ 2) 5 1 = q11EdgeS004G031082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge8 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (-362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-362027650554304463089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH6)) = q11EdgeS004G031082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P00AtanDown ^ 2) 5 0 q11EdgeS004G031082P00AtanH6 q11EdgeS004G031082P00AtanH5 q11EdgeS004G031082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e57d11d5b6f48523 : q11EdgeS004G031082P00AtanH4 = N3.frac (827878252130068817442695) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanH4_exact : hsum (-q11EdgeS004G031082P00AtanDown ^ 2) 4 2 = q11EdgeS004G031082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge8 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (-362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P00AtanH4 = N3.frac (827878252130068817442695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e57d11d5b6f48523
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-362027650554304463089 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-362027650554304463089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH5) = N3.frac (-362027650554304463089) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-362027650554304463089 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827878252130068817442695 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH5)) = N3.frac (827878252130068817442695) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827878252130068817442695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827878252130068817442695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH5)) = q11EdgeS004G031082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P00AtanDown ^ 2) 4 1 q11EdgeS004G031082P00AtanH5 q11EdgeS004G031082P00AtanH4 q11EdgeS004G031082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe891792bbeae889 : q11EdgeS004G031082P00AtanH3 = N3.frac (563092082581614542470511715773266464537566369119) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanH3_exact : hsum (-q11EdgeS004G031082P00AtanDown ^ 2) 3 3 = q11EdgeS004G031082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge8 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (-362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P00AtanH3 = N3.frac (563092082581614542470511715773266464537566369119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fe891792bbeae889
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P00AtanH4 = N3.frac (827878252130068817442695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e57d11d5b6f48523
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-362027650554304463089 : Int) * (827878252130068817442695 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-299714818563652918367075446961944210000184855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH4) = N3.frac (-299714818563652918367075446961944210000184855) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-299714818563652918367075446961944210000184855 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563092082581614542470511715773266464537566369119 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH4)) = N3.frac (563092082581614542470511715773266464537566369119) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563092082581614542470511715773266464537566369119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563092082581614542470511715773266464537566369119 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH4)) = q11EdgeS004G031082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P00AtanDown ^ 2) 3 2 q11EdgeS004G031082P00AtanH4 q11EdgeS004G031082P00AtanH3 q11EdgeS004G031082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e914dbb92d8510a : q11EdgeS004G031082P00AtanH2 = N3.frac (297912614126852532540660397041144990033253016710047822044200778018564053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanH2_exact : hsum (-q11EdgeS004G031082P00AtanDown ^ 2) 2 4 = q11EdgeS004G031082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge8 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (-362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P00AtanH2 = N3.frac (297912614126852532540660397041144990033253016710047822044200778018564053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6e914dbb92d8510a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P00AtanH3 = N3.frac (563092082581614542470511715773266464537566369119) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fe891792bbeae889
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-362027650554304463089 : Int) * (563092082581614542470511715773266464537566369119 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-203854903702752300521493248745734975207128129416409125255210484948591 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH3) = N3.frac (-203854903702752300521493248745734975207128129416409125255210484948591) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-203854903702752300521493248745734975207128129416409125255210484948591 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297912614126852532540660397041144990033253016710047822044200778018564053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH3)) = N3.frac (297912614126852532540660397041144990033253016710047822044200778018564053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297912614126852532540660397041144990033253016710047822044200778018564053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297912614126852532540660397041144990033253016710047822044200778018564053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH3)) = q11EdgeS004G031082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P00AtanDown ^ 2) 2 3 q11EdgeS004G031082P00AtanH3 q11EdgeS004G031082P00AtanH2 q11EdgeS004G031082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a1b199806ffdeeb : q11EdgeS004G031082P00AtanH1 = N3.frac (37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanH1_exact : hsum (-q11EdgeS004G031082P00AtanDown ^ 2) 1 5 = q11EdgeS004G031082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge8 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (-362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P00AtanH1 = N3.frac (37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2a1b199806ffdeeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P00AtanH2 = N3.frac (297912614126852532540660397041144990033253016710047822044200778018564053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6e914dbb92d8510a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-362027650554304463089 : Int) * (297912614126852532540660397041144990033253016710047822044200778018564053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-107852603762835515873269242576303336494389449437133914085832806983956931167761670672920739717 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH2) = N3.frac (-107852603762835515873269242576303336494389449437133914085832806983956931167761670672920739717) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-107852603762835515873269242576303336494389449437133914085832806983956931167761670672920739717 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH2)) = N3.frac (37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH2)) = q11EdgeS004G031082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P00AtanDown ^ 2) 1 4 q11EdgeS004G031082P00AtanH2 q11EdgeS004G031082P00AtanH1 q11EdgeS004G031082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76b1bcaeb736e07d : q11EdgeS004G031082P00AtanH0 = N3.frac (8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanH0_exact : hsum (-q11EdgeS004G031082P00AtanDown ^ 2) 0 6 = q11EdgeS004G031082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge8 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (-362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P00AtanH0 = N3.frac (8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_76b1bcaeb736e07d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P00AtanH1 = N3.frac (37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2a1b199806ffdeeb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-362027650554304463089 : Int) * (37536572238898467358367607079229005079736746465509367997670042697085009488458700659596262768763 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-13589277057510340247435610216881589114396906086353293432209579717873559855521817171737655570225838886500135275688907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH1) = N3.frac (-13589277057510340247435610216881589114396906086353293432209579717873559855521817171737655570225838886500135275688907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-13589277057510340247435610216881589114396906086353293432209579717873559855521817171737655570225838886500135275688907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH1)) = N3.frac (8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P00AtanDown ^ 2)) * q11EdgeS004G031082P00AtanH1)) = q11EdgeS004G031082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P00AtanDown ^ 2) 0 5 q11EdgeS004G031082P00AtanH1 q11EdgeS004G031082P00AtanH0 q11EdgeS004G031082P00AtanH1_exact hBridge33
theorem q11EdgeS004G031082P00AtanP0_exact : (q11EdgeS004G031082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa922e671f3381d7 : q11EdgeS004G031082P00AtanP1 = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanP1_exact : (q11EdgeS004G031082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P00AtanP1 = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aa922e671f3381d7
  have hBridge2 : q11EdgeS004G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge10 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (362027650554304463089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P00AtanP0 * (q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (362027650554304463089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (362027650554304463089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P00AtanP0 * (q11EdgeS004G031082P00AtanDown ^ 2)) = q11EdgeS004G031082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00AtanDown ^ 2) 0 q11EdgeS004G031082P00AtanP0 q11EdgeS004G031082P00AtanP1 q11EdgeS004G031082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5678e18dd81d3eae : q11EdgeS004G031082P00AtanP2 = N3.frac (131064019765869584620498259500384563421921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanP2_exact : (q11EdgeS004G031082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P00AtanP2 = N3.frac (131064019765869584620498259500384563421921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5678e18dd81d3eae
  have hBridge2 : q11EdgeS004G031082P00AtanP1 = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aa922e671f3381d7
  have hBridge3 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge10 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (362027650554304463089 : Int) * (362027650554304463089 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (131064019765869584620498259500384563421921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P00AtanP1 * (q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (131064019765869584620498259500384563421921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131064019765869584620498259500384563421921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (131064019765869584620498259500384563421921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P00AtanP1 * (q11EdgeS004G031082P00AtanDown ^ 2)) = q11EdgeS004G031082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00AtanDown ^ 2) 1 q11EdgeS004G031082P00AtanP1 q11EdgeS004G031082P00AtanP2 q11EdgeS004G031082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1340f6085b48ec25 : q11EdgeS004G031082P00AtanP3 = N3.frac (47448799148040687033241550306275137147933676932261588477973969) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanP3_exact : (q11EdgeS004G031082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P00AtanP3 = N3.frac (47448799148040687033241550306275137147933676932261588477973969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1340f6085b48ec25
  have hBridge2 : q11EdgeS004G031082P00AtanP2 = N3.frac (131064019765869584620498259500384563421921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5678e18dd81d3eae
  have hBridge3 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge10 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131064019765869584620498259500384563421921 : Int) * (362027650554304463089 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (47448799148040687033241550306275137147933676932261588477973969 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P00AtanP2 * (q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (47448799148040687033241550306275137147933676932261588477973969) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47448799148040687033241550306275137147933676932261588477973969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (47448799148040687033241550306275137147933676932261588477973969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P00AtanP2 * (q11EdgeS004G031082P00AtanDown ^ 2)) = q11EdgeS004G031082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00AtanDown ^ 2) 2 q11EdgeS004G031082P00AtanP2 q11EdgeS004G031082P00AtanP3 q11EdgeS004G031082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_20c0de797d452f4a : q11EdgeS004G031082P00AtanP4 = N3.frac (17177777277188253167002403992025209992859954819941087619666837182024479589063330241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanP4_exact : (q11EdgeS004G031082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P00AtanP4 = N3.frac (17177777277188253167002403992025209992859954819941087619666837182024479589063330241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_20c0de797d452f4a
  have hBridge2 : q11EdgeS004G031082P00AtanP3 = N3.frac (47448799148040687033241550306275137147933676932261588477973969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1340f6085b48ec25
  have hBridge3 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge10 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47448799148040687033241550306275137147933676932261588477973969 : Int) * (362027650554304463089 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (17177777277188253167002403992025209992859954819941087619666837182024479589063330241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P00AtanP3 * (q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (17177777277188253167002403992025209992859954819941087619666837182024479589063330241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17177777277188253167002403992025209992859954819941087619666837182024479589063330241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (17177777277188253167002403992025209992859954819941087619666837182024479589063330241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P00AtanP3 * (q11EdgeS004G031082P00AtanDown ^ 2)) = q11EdgeS004G031082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00AtanDown ^ 2) 3 q11EdgeS004G031082P00AtanP3 q11EdgeS004G031082P00AtanP4 q11EdgeS004G031082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b30b013f6c464a5f : q11EdgeS004G031082P00AtanP5 = N3.frac (6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanP5_exact : (q11EdgeS004G031082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P00AtanP5 = N3.frac (6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b30b013f6c464a5f
  have hBridge2 : q11EdgeS004G031082P00AtanP4 = N3.frac (17177777277188253167002403992025209992859954819941087619666837182024479589063330241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_20c0de797d452f4a
  have hBridge3 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge10 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17177777277188253167002403992025209992859954819941087619666837182024479589063330241 : Int) * (362027650554304463089 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P00AtanP4 * (q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P00AtanP4 * (q11EdgeS004G031082P00AtanDown ^ 2)) = q11EdgeS004G031082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00AtanDown ^ 2) 4 q11EdgeS004G031082P00AtanP4 q11EdgeS004G031082P00AtanP5 q11EdgeS004G031082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10373e5ec722bc30 : q11EdgeS004G031082P00AtanP6 = N3.frac (2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanP6_exact : (q11EdgeS004G031082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P00AtanP6 = N3.frac (2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_10373e5ec722bc30
  have hBridge2 : q11EdgeS004G031082P00AtanP5 = N3.frac (6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b30b013f6c464a5f
  have hBridge3 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19027024217 : Int) * (19027024217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (362027650554304463089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P00AtanDown ^ 2) = (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanDown) := pow_two q11EdgeS004G031082P00AtanDown
  have hBridge10 : (q11EdgeS004G031082P00AtanDown ^ 2) = N3.frac (362027650554304463089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6218830349405580512349196860896576910843410485414159869428321091571075809342424068993552275655801974449 : Int) * (362027650554304463089 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P00AtanP5 * (q11EdgeS004G031082P00AtanDown ^ 2)) = N3.frac (2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P00AtanP5 * (q11EdgeS004G031082P00AtanDown ^ 2)) = q11EdgeS004G031082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P00AtanDown ^ 2) 5 q11EdgeS004G031082P00AtanP5 q11EdgeS004G031082P00AtanP6 q11EdgeS004G031082P00AtanP5_exact hBridge19
def q11EdgeS004G031082P00AtanSeries : QI := ⟨((159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343 : Rat) / (45045 * 2 ^ 494)), ((159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G031082P00AtanShifted : QI := ⟨((117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367 : Rat) / (4295825958251953125 * 2 ^ 494)), ((23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G031082P00AtanPositive : QI := ⟨((45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259 : Rat) / (859165191650390625 * 2 ^ 494)), ((228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G031082P00AtanValue : QI := ⟨((570667999221 : Rat) / 549755813888), ((285333999611 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9a19fa9ea1c06451 : q11EdgeS004G031082P00AtanSeries.lo = N3.frac (159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1341912ae0ccc7dc : q11EdgeS004G031082P00AtanSeries.hi = N3.frac (159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanSeries_exact : atser q11EdgeS004G031082P00AtanRatio = q11EdgeS004G031082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P00AtanRatio q11EdgeS004G031082P00AtanDown q11EdgeS004G031082P00AtanUp q11EdgeS004G031082P00AtanH0 q11EdgeS004G031082P00AtanP6 q11EdgeS004G031082P00AtanSeries
    q11EdgeS004G031082P00AtanDown_exact q11EdgeS004G031082P00AtanUp_exact q11EdgeS004G031082P00AtanH0_exact q11EdgeS004G031082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P00AtanDown = N3.frac (19027024217) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G031082P00AtanUp = N3.frac (76108096869) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P00AtanH0 = N3.frac (8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_76b1bcaeb736e07d
  have hBridge7 : q11EdgeS004G031082P00AtanP6 = N3.frac (2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_10373e5ec722bc30
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (19027024217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19027024217 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G031082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19027024217 : Int) * (8519407689849169064161744011470469775548184129673820000595342710639090561284342855862664380253288704575685238875130933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (162098976429256164861132730111203354199721853885678841462226540172744399656413314141429855589222620775854121749446546101236804461 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanH0) = N3.frac (162098976429256164861132730111203354199721853885678841462226540172744399656413314141429855589222620775854121749446546101236804461) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19027024217 : Int) * (2251388540591106627640414295135847732136540699742898445524570680448387251262085410980842099221043884435374953664659041612961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (42837224283703273298943364361462760104186489044614254396767661605419632648357762928654880344931918825171628614852720481817819688076537 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanP6) = N3.frac (42837224283703273298943364361462760104186489044614254396767661605419632648357762928654880344931918825171628614852720481817819688076537) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (42837224283703273298943364361462760104186489044614254396767661605419632648357762928654880344931918825171628614852720481817819688076537 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (42837224283703273298943364361462760104186489044614254396767661605419632648357762928654880344931918825171628614852720481817819688076537 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanP6) / (13 : Rat)) = N3.frac (42837224283703273298943364361462760104186489044614254396767661605419632648357762928654880344931918825171628614852720481817819688076537) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((162098976429256164861132730111203354199721853885678841462226540172744399656413314141429855589222620775854121749446546101236804461 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (42837224283703273298943364361462760104186489044614254396767661605419632648357762928654880344931918825171628614852720481817819688076537 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanH0) - ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanP6) / (13 : Rat))) = N3.frac (159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((162098976429256164861132730111203354199721853885678841462226540172744399656413314141429855589222620775854121749446546101236804461 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (42837224283703273298943364361462760104186489044614254396767661605419632648357762928654880344931918825171628614852720481817819688076537 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (159222080824975307305773111651277059453348404742890705782372992447919461086426160091701985133198818735507042415234556083745758338430033413561613493554753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanH0) + ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanP6) / (13 : Rat))) = N3.frac (159222080824975307305773111651277059453348404742890705782372992447919461086426160091701985133198818735507042415234556083745758338430033413561613493554753) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76108096869 : Int) * 274877906944 - (19027024217 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G031082P00AtanUp - q11EdgeS004G031082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((159222080824975307305773111651277059453348404742890705782372992447919461086426160091701985133198818735507042415234556083745758338430033413561613493554753 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanH0) + ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P00AtanUp - q11EdgeS004G031082P00AtanDown)) = N3.frac (159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G031082P00AtanSeries.lo = N3.frac (159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a19fa9ea1c06451
  have hBridge52 : q11EdgeS004G031082P00AtanSeries.hi = N3.frac (159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1341912ae0ccc7dc
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanH0) - ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanP6) / (13 : Rat))) = q11EdgeS004G031082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanH0) + ((q11EdgeS004G031082P00AtanDown * q11EdgeS004G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P00AtanUp - q11EdgeS004G031082P00AtanDown)) = q11EdgeS004G031082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_710bd1d8fc3928ee : q11EdgeS004G031082P00AtanShifted.lo = N3.frac (117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dad7c5f35a08c67b : q11EdgeS004G031082P00AtanShifted.hi = N3.frac (23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanShifted_exact : atanS q11EdgeS004G031082P00AtanReduced = q11EdgeS004G031082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P00AtanReduced q11EdgeS004G031082P00AtanRatio q11EdgeS004G031082P00AtanIndex q11EdgeS004G031082P00AtanSeries q11EdgeS004G031082P00AtanShifted
    q11EdgeS004G031082P00AtanIndex_exact q11EdgeS004G031082P00AtanRatio_exact q11EdgeS004G031082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P00AtanSeries.lo = N3.frac (159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a19fa9ea1c06451
  have hBridge9 : q11EdgeS004G031082P00AtanSeries.hi = N3.frac (159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1341912ae0ccc7dc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (159222080824975010443808825587593097775833379805963183770003913271136491486531234533647732013901723157186252037037097644359457409077094416071175123153343 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G031082P00AtanSeries.lo) = N3.frac (117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (159222080827070696127270430843903894072632575254888131388271247937543763551840041482618337738397428391788737123118367142034030977471061645904714113044033 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G031082P00AtanSeries.hi) = N3.frac (23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P00AtanShifted.lo = N3.frac (117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_710bd1d8fc3928ee
  have hBridge21 : q11EdgeS004G031082P00AtanShifted.hi = N3.frac (23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dad7c5f35a08c67b
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G031082P00AtanSeries.lo) = q11EdgeS004G031082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G031082P00AtanSeries.hi) = q11EdgeS004G031082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_efe278496e2014d2 : q11EdgeS004G031082P00AtanPositive.lo = N3.frac (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71e94072df907516 : q11EdgeS004G031082P00AtanPositive.hi = N3.frac (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P00AtanPositive_exact : atanP q11EdgeS004G031082P00AtanMagnitude = q11EdgeS004G031082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P00AtanMagnitude q11EdgeS004G031082P00AtanReduced q11EdgeS004G031082P00AtanShifted q11EdgeS004G031082P00AtanPositive
    q11EdgeS004G031082P00AtanReduced_exact q11EdgeS004G031082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P00AtanMagnitude = N3.frac (10227006711469332409551) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (10227006711469332409551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4196888748819332409550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082P00AtanShifted.lo = N3.frac (117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_710bd1d8fc3928ee
  have hBridge24 : q11EdgeS004G031082P00AtanShifted.hi = N3.frac (23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dad7c5f35a08c67b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (23411213592045409184313736158984463821704142603227223002717962757295211096277199636619665288019688015784874687572072763481691526357790189313178798993364105320502818429 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P00AtanShifted.hi) = N3.frac (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (117056067960027185760191202230635233763833768771893214625079723584958003759303445117664214616618946072977147231173238848924362298177373426630589045274759627568241684367 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P00AtanShifted.lo) = N3.frac (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082P00AtanPositive.lo = N3.frac (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_efe278496e2014d2
  have hBridge46 : q11EdgeS004G031082P00AtanPositive.hi = N3.frac (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71e94072df907516
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P00AtanShifted.hi) = q11EdgeS004G031082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P00AtanShifted.lo) = q11EdgeS004G031082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082P00AtanValue_exact : atanI q11EdgeS004G031082P00AtanArgument = q11EdgeS004G031082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P00AtanArgument q11EdgeS004G031082P00AtanMagnitude q11EdgeS004G031082P00AtanPositive q11EdgeS004G031082P00AtanValue
    q11EdgeS004G031082P00AtanMagnitude_exact q11EdgeS004G031082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P00AtanArgument = N3.frac (10227006711469332409551) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (10227006711469332409551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10227006711469332409551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P00AtanPositive.lo = N3.frac (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_efe278496e2014d2
  have hBridge10 : q11EdgeS004G031082P00AtanPositive.hi = N3.frac (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71e94072df907516
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1141335998442 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41393211259973226444235020823547227810705950139076038402250411842628830151973642973275760831531694746177016905957203086729060811403434955501197430975428900630491561984 rfl
  have hInt13 : (45615056852528043675722662692485882798764452466216737657643632177980752312028152254327575147163024513775085755202977323523891567582623093221610560512453022334898768259 : Int) * 1099511627776 < ((1141335998442 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2550277317834232950322493931463139765058300903531344563515439796847691715256464013698985547372991454102484379156472328372643583744546548130627874624571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P00AtanPositive.lo) = N3.frac (1141335998442) 1099511627776 := root129_rdn_cert (1141335998442 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1141335998444 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206997185982463754262756771354684312385938696009111428831292435610025077513970332511576950039085609517990498344292967888188674265968190008742796154646193429902197260287 rfl
  have hInt17 : (228075284262840078541089379241161685823373144444201847866122357367486997856367460628058900605975369249497023642174628741110540703652534871420900362133025548299561881713 : Int) * 1099511627776 ≤ (1141335998444 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12720256906573542710030802420367525492882559203925485997536822587357531822180202423296781855437821483407008081275409187319847709771717509416330373353806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS004G031082P00AtanPositive.hi) = N3.frac (1141335998444) 1099511627776 := root129_rup_cert (1141335998444 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P00AtanValue.lo = N3.frac (570667999221) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G031082P00AtanValue.hi = N3.frac (285333999611) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1141335998442 : Int) * 549755813888 = (570667999221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P00AtanPositive.lo) = q11EdgeS004G031082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1141335998444 : Int) * 274877906944 = (285333999611 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P00AtanPositive.hi) = q11EdgeS004G031082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P00 : EV := ⟨⟨((408535609185 : Rat) / 1099511627776), ((204267804595 : Rat) / 549755813888)⟩, ⟨((1363361413587 : Rat) / 2199023255552), ((1363361413589 : Rat) / 2199023255552)⟩, ⟨((570667999221 : Rat) / 549755813888), ((285333999611 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G031082P00AtU_exact : edge q11EdgeS004G031082P00U q11EdgeS004G031082Y = q11EdgeS004G031082P00 := by
  refine q11Edge082_exact q11EdgeS004G031082P00U q11EdgeS004G031082Y q11EdgeS004G031082P00LogArgument q11EdgeS004G031082P00AtanArgument q11EdgeS004G031082P00LogValue q11EdgeS004G031082P00AtanValue q11EdgeS004G031082P00
    q11EdgeS004G031082P00LogArgument_exact q11EdgeS004G031082P00AtanArgument_exact q11EdgeS004G031082P00LogValue_exact q11EdgeS004G031082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P00U = N3.frac (10227006711469332409551) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (10227006711469332409551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10227006711469332409551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P00LogValue.lo = N3.frac (1363361413587) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082P00LogValue.hi = N3.frac (1363361413589) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1363361413587 : Int) * (2199023255552 : Int) = (1363361413587 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.lo) = N3.frac (1363361413587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1363361413589 : Int) * (2199023255552 : Int) = (1363361413589 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.hi) = N3.frac (1363361413589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P00AtanValue.lo = N3.frac (570667999221) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G031082P00AtanValue.hi = N3.frac (285333999611) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1363361413587 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-835661841965 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.lo) - (1 : Rat)) = N3.frac (-835661841965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2808939871321224941199947726848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10227006711469332409551 : Int) * (-835661841965 : Int) * (2808939871321224941199947726848000 : Int) = (-1709263853258975922594852083721543 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1709263853258975922594852083721543) (2808939871321224941199947726848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (570667999221 : Int) * (5486210686174267463281147904 : Int) = (5376867738768887979836953125 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P00AtanValue.lo) = N3.frac (5376867738768887979836953125) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2808939871321224941199947726848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2808939871321224941199947726848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1709263853258975922594852083721543 : Int) * 5486210686174267463281147904 + (5376867738768887979836953125 : Int) * 2808939871321224941199947726848000) * (2808939871321224941199947726848000 : Int) = (1043692428990694723081667916278457 : Int) * 2808939871321224941199947726848000 * 5486210686174267463281147904 := rfl
  have hBridge57 : ((q11EdgeS004G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P00AtanValue.lo)) = N3.frac (1043692428990694723081667916278457) (2808939871321224941199947726848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1363361413589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-835661841963 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.hi) - (1 : Rat)) = N3.frac (-835661841963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1080361488969701900461518356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10227006711469332409551 : Int) * (-835661841963 : Int) * (1080361488969701900461518356480000 : Int) = (-657409174328801969196255519522201 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.hi) - (1 : Rat))) = N3.frac (-657409174328801969196255519522201) (1080361488969701900461518356480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (285333999611 : Int) * (2743105343087133731640573952 : Int) = (2688433869389155019576796875 : Int) * 1277357965282692449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P00AtanValue.hi) = N3.frac (2688433869389155019576796875) (2743105343087133731640573952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1080361488969701900461518356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-657409174328801969196255519522201 : Int) * 2743105343087133731640573952 + (2688433869389155019576796875 : Int) * 1080361488969701900461518356480000) * (14044699356606124705999738634240000 : Int) = (5218462144998048100681878246211387 : Int) * 1080361488969701900461518356480000 * 2743105343087133731640573952 := rfl
  have hBridge77 : ((q11EdgeS004G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P00AtanValue.hi)) = N3.frac (5218462144998048100681878246211387) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2808939871321224941199947726848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (408535609185 : Int) * 2808939871321224941199947726848000 ≤ (1043692428990694723081667916278457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2793905559081800134396684252741632 rfl
  have hInt80 : (1043692428990694723081667916278457 : Int) * 1099511627776 < ((408535609185 : Int)+1) * 2808939871321224941199947726848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15034312239424806803263474106367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P00AtanValue.lo))) = N3.frac (408535609185) 1099511627776 := root129_rdn_cert (408535609185 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14044699356606124705999738634240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((408535609190 : Int)-1) * 14044699356606124705999738634240000 < (5218462144998048100681878246211387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6800895229370339822908971325325311 rfl
  have hInt84 : (5218462144998048100681878246211387 : Int) * 1099511627776 ≤ (408535609190 : Int) * 14044699356606124705999738634240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7243804127235784883090767308914688 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P00AtanValue.hi))) = N3.frac (408535609190) 1099511627776 := root129_rup_cert (408535609190 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P00.g.lo = N3.frac (408535609185) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (408535609185 : Int) * 1099511627776 = (408535609185 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P00AtanValue.lo))) = q11EdgeS004G031082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P00.g.hi = N3.frac (204267804595) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (408535609190 : Int) * 549755813888 = (204267804595 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P00AtanValue.hi))) = q11EdgeS004G031082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P00.l.lo = N3.frac (1363361413587) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1363361413587 : Int) * 2199023255552 = (1363361413587 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.lo) = q11EdgeS004G031082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P00.l.hi = N3.frac (1363361413589) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1363361413589 : Int) * 2199023255552 = (1363361413589 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P00LogValue.hi) = q11EdgeS004G031082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P00.a.lo = N3.frac (570667999221) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (570667999221 : Int) * 549755813888 = (570667999221 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G031082P00AtanValue.lo = q11EdgeS004G031082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P00.a.hi = N3.frac (285333999611) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (285333999611 : Int) * 274877906944 = (285333999611 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G031082P00AtanValue.hi = q11EdgeS004G031082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P00_exact : edge (q11EdgeS004G031082X - pinnedEdge 0) q11EdgeS004G031082Y = q11EdgeS004G031082P00 := by
  rw [q11EdgeS004G031082P00U_exact]
  exact q11EdgeS004G031082P00AtU_exact

end Li2Lean.P0.Q11Data
end
