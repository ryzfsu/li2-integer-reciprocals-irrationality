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
def q11EdgeS004G031082P02U : Rat := ((8630309254865966848301 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082P02LogArgument : Rat := ((110844560478099346720871067537264367146586601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082P02AtanArgument : Rat := ((8630309254865966848301 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082P02U_exact : q11EdgeS004G031082X - pinnedEdge 2 = q11EdgeS004G031082P02U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (16 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (8630309254865966848301 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 2) = N3.frac (8630309254865966848301) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P02U = N3.frac (8630309254865966848301) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8630309254865966848301 : Int) * 6386789826413462245000 = (8630309254865966848301 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 2) = q11EdgeS004G031082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P02LogArgument_exact : q11EdgeS004G031082P02U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P02LogArgument := by
  have hBridge1 : q11EdgeS004G031082P02U = N3.frac (8630309254865966848301) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8630309254865966848301 : Int) * (8630309254865966848301 : Int) * (40791084286778503195773189768040440025000000 : Int) = (74482237834625159925848567537264367146586601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082P02U * q11EdgeS004G031082P02U) = N3.frac (74482237834625159925848567537264367146586601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02U ^ 2) = (q11EdgeS004G031082P02U * q11EdgeS004G031082P02U) := pow_two q11EdgeS004G031082P02U
  have hBridge8 : (q11EdgeS004G031082P02U ^ 2) = N3.frac (74482237834625159925848567537264367146586601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74482237834625159925848567537264367146586601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (110844560478099346720871067537264367146586601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P02U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (110844560478099346720871067537264367146586601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P02LogArgument = N3.frac (110844560478099346720871067537264367146586601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110844560478099346720871067537264367146586601 : Int) * 40791084286778503195773189768040440025000000 = (110844560478099346720871067537264367146586601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082P02U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P02AtanArgument_exact : q11EdgeS004G031082P02U / q11EdgeS004G031082Y = q11EdgeS004G031082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P02U = N3.frac (8630309254865966848301) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8630309254865966848301 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (8630309254865966848301 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P02U / q11EdgeS004G031082Y) = N3.frac (8630309254865966848301) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P02AtanArgument = N3.frac (8630309254865966848301) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8630309254865966848301 : Int) * 6030117962650000000000 = (8630309254865966848301 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P02U / q11EdgeS004G031082Y) = q11EdgeS004G031082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P02LogK : Int := 2
def q11EdgeS004G031082P02LogDown : Rat := ((373472798199 : Rat) / 549755813888)
def q11EdgeS004G031082P02LogUp : Rat := ((746945596399 : Rat) / 1099511627776)
def q11EdgeS004G031082P02LogY : Rat := ((-176283015689 : Rat) / 923228612087)
theorem q11EdgeS004G031082P02LogK_exact : logRed q11EdgeS004G031082P02LogArgument = q11EdgeS004G031082P02LogK := by
  have hBridge1 : q11EdgeS004G031082P02LogArgument = N3.frac (110844560478099346720871067537264367146586601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11514544303981250068813549728870340356973401 : Int) * 110844560478099346720871067537264367146586601 + (-31289303160153932053922611403091194793312980 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P02LogArgument.num = (110844560478099346720871067537264367146586601 : Int) ∧ q11EdgeS004G031082P02LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (11514544303981250068813549728870340356973401) (-31289303160153932053922611403091194793312980) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 110844560478099346720871067537264367146586601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (110844560478099346720871067537264367146586601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 110844560478099346720871067537264367146586601 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (110844560478099346720871067537264367146586601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (110844560478099346720871067537264367146586601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P02LogArgument / pow2z (2 : Int)) = N3.frac (110844560478099346720871067537264367146586601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (110844560478099346720871067537264367146586601 : Int) * 3 ≤ (4 : Int) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320123667154158010969757833676853938960240197 rfl
  have hBridge42 : (q11EdgeS004G031082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (163164337147114012783092759072161760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163164337147114012783092759072161760099999999 rfl
  have hInt45 : (2 : Int) * 163164337147114012783092759072161760100000000 ≤ (110844560478099346720871067537264367146586601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6205007140070014596427684467469581239759803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 110844560478099346720871067537264367146586601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G031082P02LogDown_exact : rdn (q11EdgeS004G031082P02LogArgument / pow2z q11EdgeS004G031082P02LogK) = q11EdgeS004G031082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogArgument = N3.frac (110844560478099346720871067537264367146586601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163164337147114012783092759072161760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110844560478099346720871067537264367146586601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (110844560478099346720871067537264367146586601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P02LogArgument / pow2z q11EdgeS004G031082P02LogK) = N3.frac (110844560478099346720871067537264367146586601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163164337147114012783092759072161760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746945596398 : Int) * 163164337147114012783092759072161760100000000 ≤ (110844560478099346720871067537264367146586601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154867368936938644409184842362029947861029376 rfl
  have hInt18 : (110844560478099346720871067537264367146586601 : Int) * 1099511627776 < ((746945596398 : Int)+1) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8296968210175368373907916710131812238970623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P02LogArgument / pow2z q11EdgeS004G031082P02LogK)) = N3.frac (746945596398) 1099511627776 := root129_rdn_cert (746945596398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P02LogDown = N3.frac (373472798199) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746945596398 : Int) * 549755813888 = (373472798199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P02LogArgument / pow2z q11EdgeS004G031082P02LogK)) = q11EdgeS004G031082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P02LogUp_exact : rup (q11EdgeS004G031082P02LogArgument / pow2z q11EdgeS004G031082P02LogK) = q11EdgeS004G031082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogArgument = N3.frac (110844560478099346720871067537264367146586601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163164337147114012783092759072161760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110844560478099346720871067537264367146586601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (110844560478099346720871067537264367146586601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P02LogArgument / pow2z q11EdgeS004G031082P02LogK) = N3.frac (110844560478099346720871067537264367146586601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163164337147114012783092759072161760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746945596399 : Int)-1) * 163164337147114012783092759072161760100000000 < (110844560478099346720871067537264367146586601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154867368936938644409184842362029947861029375 rfl
  have hInt18 : (110844560478099346720871067537264367146586601 : Int) * 1099511627776 ≤ (746945596399 : Int) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8296968210175368373907916710131812238970624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P02LogArgument / pow2z q11EdgeS004G031082P02LogK)) = N3.frac (746945596399) 1099511627776 := root129_rup_cert (746945596399 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P02LogUp = N3.frac (746945596399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746945596399 : Int) * 1099511627776 = (746945596399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P02LogArgument / pow2z q11EdgeS004G031082P02LogK)) = q11EdgeS004G031082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P02LogY_exact : logCoordinate q11EdgeS004G031082P02LogDown = q11EdgeS004G031082P02LogY := by
  have hBridge1 : q11EdgeS004G031082P02LogDown = N3.frac (373472798199) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((373472798199 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-176283015689 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P02LogDown - (1 : Rat)) = N3.frac (-176283015689) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((373472798199 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (923228612087 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P02LogDown + (1 : Rat)) = N3.frac (923228612087) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-176283015689 : Int) * 549755813888 * (923228612087 : Int) = (-176283015689 : Int) * 549755813888 * (923228612087 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P02LogDown - (1 : Rat)) / (q11EdgeS004G031082P02LogDown + (1 : Rat))) = N3.frac (-176283015689) (923228612087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P02LogDown = ((q11EdgeS004G031082P02LogDown - (1 : Rat)) / (q11EdgeS004G031082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P02LogDown = N3.frac (-176283015689) (923228612087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt23 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-176283015689 : Int) * 923228612087 = (-176283015689 : Int) * 923228612087 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P02LogDown = q11EdgeS004G031082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P02LogH0 : Rat := ((143471737715771595148964769464066049087263721783330772728325879823855622563973184591605924944730786556024770579891526839812 : Rat) / 141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435)
def q11EdgeS004G031082P02LogH1 : Rat := ((56664406800058683423730619470386737453583192476915074873645461268024343609388310859894781657633737 : Rat) / 166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115)
def q11EdgeS004G031082P02LogH2 : Rat := ((40057422371910302398547172657699460168827192451160956699545683584046837792 : Rat) / 195059041633973642365199337655703882631265701501709002983831097692646077835)
def q11EdgeS004G031082P02LogH3 : Rat := ((6729463797070905278447772989753345939826705172045 : Rat) / 45769647850310351533747463864628701226769551926943)
def q11EdgeS004G031082P02LogH4 : Rat := ((877776644229149593523068 : Rat) / 7671159631584794902460121)
def q11EdgeS004G031082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P02LogP1 : Rat := ((31075701620408220144721 : Rat) / 852351070176088322495569)
def q11EdgeS004G031082P02LogP2 : Rat := ((965699231200642079225412671982596034184167841 : Rat) / 726502346830323040218213712136963511536024633761)
def q11EdgeS004G031082P02LogP3 : Rat := ((30009781163848765486343009464067608499840202609983544079219974117361 : Rat) / 619235052806265531318093135414932960734176830164155565028035230770305009)
def q11EdgeS004G031082P02LogP4 : Rat := ((932575005141511164268701429938393246520478305779326986130779002298680958347802981658601281 : Rat) / 527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121)
def q11EdgeS004G031082P02LogP5 : Rat := ((28980422598428262720275026148195250012953677583290285669089344326563390945342809173053173221130844743544255987601 : Rat) / 449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849)
def q11EdgeS004G031082P02LogP6 : Rat := ((900586965502092165577442361193820771218987943613264342684902455360912861490151574210687697975616862934685035512073713923346751001604321 : Rat) / 383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081)
theorem q11EdgeS004G031082P02LogH6_exact : hsum (q11EdgeS004G031082P02LogY ^ 2) 6 0 = q11EdgeS004G031082P02LogH6 := by
  have hBridge1 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt2 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge6 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge8 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P02LogH5_exact : hsum (q11EdgeS004G031082P02LogY ^ 2) 5 1 = q11EdgeS004G031082P02LogH5 := by
  have hBridge1 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt2 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge6 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge8 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31075701620408220144721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 852351070176088322495569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH6)) = q11EdgeS004G031082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 5 0 q11EdgeS004G031082P02LogH6 q11EdgeS004G031082P02LogH5 q11EdgeS004G031082P02LogH6_exact hBridge32
theorem q11EdgeS004G031082P02LogH4_exact : hsum (q11EdgeS004G031082P02LogY ^ 2) 4 2 = q11EdgeS004G031082P02LogH4 := by
  have hBridge1 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt2 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge6 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge8 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogH4 = N3.frac (877776644229149593523068) (7671159631584794902460121) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31075701620408220144721 : Int) * (1 : Int) * (852351070176088322495569 : Int) = (2825063783673474558611 : Int) * 852351070176088322495569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH5) = N3.frac (2825063783673474558611) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7671159631584794902460121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 852351070176088322495569 + (2825063783673474558611 : Int) * 9) * (7671159631584794902460121 : Int) = (877776644229149593523068 : Int) * 9 * 852351070176088322495569 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH5)) = N3.frac (877776644229149593523068) (7671159631584794902460121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7671159631584794902460121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7671159631584794902460121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (877776644229149593523068 : Int) * 7671159631584794902460121 = (877776644229149593523068 : Int) * 7671159631584794902460121 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH5)) = q11EdgeS004G031082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 4 1 q11EdgeS004G031082P02LogH5 q11EdgeS004G031082P02LogH4 q11EdgeS004G031082P02LogH5_exact hBridge32
theorem q11EdgeS004G031082P02LogH3_exact : hsum (q11EdgeS004G031082P02LogY ^ 2) 3 3 = q11EdgeS004G031082P02LogH3 := by
  have hBridge1 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt2 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge6 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge8 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogH3 = N3.frac (6729463797070905278447772989753345939826705172045) (45769647850310351533747463864628701226769551926943) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P02LogH4 = N3.frac (877776644229149593523068) (7671159631584794902460121) := rfl
  have hInt19 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7671159631584794902460121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6538521121472907361963923409232671603824221703849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31075701620408220144721 : Int) * (877776644229149593523068 : Int) * (6538521121472907361963923409232671603824221703849 : Int) = (27277525085428273783407082931524905143211924028 : Int) * 852351070176088322495569 * 7671159631584794902460121 := rfl
  have hBridge23 : ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH4) = N3.frac (27277525085428273783407082931524905143211924028) (6538521121472907361963923409232671603824221703849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6538521121472907361963923409232671603824221703849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45769647850310351533747463864628701226769551926943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6538521121472907361963923409232671603824221703849 + (27277525085428273783407082931524905143211924028 : Int) * 7) * (45769647850310351533747463864628701226769551926943 : Int) = (6729463797070905278447772989753345939826705172045 : Int) * 7 * 6538521121472907361963923409232671603824221703849 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH4)) = N3.frac (6729463797070905278447772989753345939826705172045) (45769647850310351533747463864628701226769551926943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45769647850310351533747463864628701226769551926943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45769647850310351533747463864628701226769551926943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6729463797070905278447772989753345939826705172045 : Int) * 45769647850310351533747463864628701226769551926943 = (6729463797070905278447772989753345939826705172045 : Int) * 45769647850310351533747463864628701226769551926943 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH4)) = q11EdgeS004G031082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 3 2 q11EdgeS004G031082P02LogH4 q11EdgeS004G031082P02LogH3 q11EdgeS004G031082P02LogH4_exact hBridge32
theorem q11EdgeS004G031082P02LogH2_exact : hsum (q11EdgeS004G031082P02LogY ^ 2) 2 4 = q11EdgeS004G031082P02LogH2 := by
  have hBridge1 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt2 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge6 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge8 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogH2 = N3.frac (40057422371910302398547172657699460168827192451160956699545683584046837792) (195059041633973642365199337655703882631265701501709002983831097692646077835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P02LogH3 = N3.frac (6729463797070905278447772989753345939826705172045) (45769647850310351533747463864628701226769551926943) := rfl
  have hInt19 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45769647850310351533747463864628701226769551926943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39011808326794728473039867531140776526253140300341800596766219538529215567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31075701620408220144721 : Int) * (6729463797070905278447772989753345939826705172045 : Int) * (39011808326794728473039867531140776526253140300341800596766219538529215567 : Int) = (209122809023114785101461025311736728514810430163831220555892809103524445 : Int) * 852351070176088322495569 * 45769647850310351533747463864628701226769551926943 := rfl
  have hBridge23 : ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH3) = N3.frac (209122809023114785101461025311736728514810430163831220555892809103524445) (39011808326794728473039867531140776526253140300341800596766219538529215567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39011808326794728473039867531140776526253140300341800596766219538529215567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (195059041633973642365199337655703882631265701501709002983831097692646077835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39011808326794728473039867531140776526253140300341800596766219538529215567 + (209122809023114785101461025311736728514810430163831220555892809103524445 : Int) * 5) * (195059041633973642365199337655703882631265701501709002983831097692646077835 : Int) = (40057422371910302398547172657699460168827192451160956699545683584046837792 : Int) * 5 * 39011808326794728473039867531140776526253140300341800596766219538529215567 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH3)) = N3.frac (40057422371910302398547172657699460168827192451160956699545683584046837792) (195059041633973642365199337655703882631265701501709002983831097692646077835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195059041633973642365199337655703882631265701501709002983831097692646077835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195059041633973642365199337655703882631265701501709002983831097692646077835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40057422371910302398547172657699460168827192451160956699545683584046837792 : Int) * 195059041633973642365199337655703882631265701501709002983831097692646077835 = (40057422371910302398547172657699460168827192451160956699545683584046837792 : Int) * 195059041633973642365199337655703882631265701501709002983831097692646077835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH3)) = q11EdgeS004G031082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 2 3 q11EdgeS004G031082P02LogH3 q11EdgeS004G031082P02LogH2 q11EdgeS004G031082P02LogH3_exact hBridge32
theorem q11EdgeS004G031082P02LogH1_exact : hsum (q11EdgeS004G031082P02LogY ^ 2) 1 5 = q11EdgeS004G031082P02LogH1 := by
  have hBridge1 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt2 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge6 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge8 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogH1 = N3.frac (56664406800058683423730619470386737453583192476915074873645461268024343609388310859894781657633737) (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P02LogH2 = N3.frac (40057422371910302398547172657699460168827192451160956699545683584046837792) (195059041633973642365199337655703882631265701501709002983831097692646077835) := rfl
  have hInt19 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195059041633973642365199337655703882631265701501709002983831097692646077835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31075701620408220144721 : Int) * (40057422371910302398547172657699460168827192451160956699545683584046837792 : Int) * (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 : Int) = (1244812505312149473499033705735656620084020105779636524584074697085125076796362097130292652096032 : Int) * 852351070176088322495569 * 195059041633973642365199337655703882631265701501709002983831097692646077835 := rfl
  have hBridge23 : ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH2) = N3.frac (1244812505312149473499033705735656620084020105779636524584074697085125076796362097130292652096032) (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 + (1244812505312149473499033705735656620084020105779636524584074697085125076796362097130292652096032 : Int) * 3) * (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 : Int) = (56664406800058683423730619470386737453583192476915074873645461268024343609388310859894781657633737 : Int) * 3 * 166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH2)) = N3.frac (56664406800058683423730619470386737453583192476915074873645461268024343609388310859894781657633737) (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56664406800058683423730619470386737453583192476915074873645461268024343609388310859894781657633737 : Int) * 166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 = (56664406800058683423730619470386737453583192476915074873645461268024343609388310859894781657633737 : Int) * 166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH2)) = q11EdgeS004G031082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 1 4 q11EdgeS004G031082P02LogH2 q11EdgeS004G031082P02LogH1 q11EdgeS004G031082P02LogH2_exact hBridge32
theorem q11EdgeS004G031082P02LogH0_exact : hsum (q11EdgeS004G031082P02LogY ^ 2) 0 6 = q11EdgeS004G031082P02LogH0 := by
  have hBridge1 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt2 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge6 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge8 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P02LogH0 = N3.frac (143471737715771595148964769464066049087263721783330772728325879823855622563973184591605924944730786556024770579891526839812) (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P02LogH1 = N3.frac (56664406800058683423730619470386737453583192476915074873645461268024343609388310859894781657633737) (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115) := rfl
  have hInt19 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31075701620408220144721 : Int) * (56664406800058683423730619470386737453583192476915074873645461268024343609388310859894781657633737 : Int) * (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 : Int) = (1760886198216054196910342330178028716358750143596782366706305026348937449889382676715871387141186989980665880392552052377 : Int) * 852351070176088322495569 * 166258782884239601850694757293953242500497517113406315047184159712817655597775846288293467016613115 := rfl
  have hBridge23 : ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH1) = N3.frac (1760886198216054196910342330178028716358750143596782366706305026348937449889382676715871387141186989980665880392552052377) (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 + (1760886198216054196910342330178028716358750143596782366706305026348937449889382676715871387141186989980665880392552052377 : Int) * 1) * (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 : Int) = (143471737715771595148964769464066049087263721783330772728325879823855622563973184591605924944730786556024770579891526839812 : Int) * 1 * 141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH1)) = N3.frac (143471737715771595148964769464066049087263721783330772728325879823855622563973184591605924944730786556024770579891526839812) (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143471737715771595148964769464066049087263721783330772728325879823855622563973184591605924944730786556024770579891526839812 : Int) * 141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 = (143471737715771595148964769464066049087263721783330772728325879823855622563973184591605924944730786556024770579891526839812 : Int) * 141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P02LogY ^ 2) * q11EdgeS004G031082P02LogH1)) = q11EdgeS004G031082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 0 5 q11EdgeS004G031082P02LogH1 q11EdgeS004G031082P02LogH0 q11EdgeS004G031082P02LogH1_exact hBridge32
theorem q11EdgeS004G031082P02LogP0_exact : (q11EdgeS004G031082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P02LogP0 := by
  have hBridge1 : q11EdgeS004G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P02LogP1_exact : (q11EdgeS004G031082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P02LogP1 := by
  have hBridge1 : q11EdgeS004G031082P02LogP1 = N3.frac (31075701620408220144721) (852351070176088322495569) := rfl
  have hBridge2 : q11EdgeS004G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt4 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge8 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge10 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31075701620408220144721 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 1 * 852351070176088322495569 := rfl
  have hBridge15 : (q11EdgeS004G031082P02LogP0 * (q11EdgeS004G031082P02LogY ^ 2)) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31075701620408220144721 : Int) * 852351070176088322495569 = (31075701620408220144721 : Int) * 852351070176088322495569 := rfl
  have hBridge19 : (q11EdgeS004G031082P02LogP0 * (q11EdgeS004G031082P02LogY ^ 2)) = q11EdgeS004G031082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 0 q11EdgeS004G031082P02LogP0 q11EdgeS004G031082P02LogP1 q11EdgeS004G031082P02LogP0_exact hBridge19
theorem q11EdgeS004G031082P02LogP2_exact : (q11EdgeS004G031082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P02LogP2 := by
  have hBridge1 : q11EdgeS004G031082P02LogP2 = N3.frac (965699231200642079225412671982596034184167841) (726502346830323040218213712136963511536024633761) := rfl
  have hBridge2 : q11EdgeS004G031082P02LogP1 = N3.frac (31075701620408220144721) (852351070176088322495569) := rfl
  have hBridge3 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt4 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge8 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge10 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge9.trans hBridge8
  have hInt11 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (726502346830323040218213712136963511536024633761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31075701620408220144721 : Int) * (31075701620408220144721 : Int) * (726502346830323040218213712136963511536024633761 : Int) = (965699231200642079225412671982596034184167841 : Int) * 852351070176088322495569 * 852351070176088322495569 := rfl
  have hBridge15 : (q11EdgeS004G031082P02LogP1 * (q11EdgeS004G031082P02LogY ^ 2)) = N3.frac (965699231200642079225412671982596034184167841) (726502346830323040218213712136963511536024633761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (726502346830323040218213712136963511536024633761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (726502346830323040218213712136963511536024633761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (965699231200642079225412671982596034184167841 : Int) * 726502346830323040218213712136963511536024633761 = (965699231200642079225412671982596034184167841 : Int) * 726502346830323040218213712136963511536024633761 := rfl
  have hBridge19 : (q11EdgeS004G031082P02LogP1 * (q11EdgeS004G031082P02LogY ^ 2)) = q11EdgeS004G031082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 1 q11EdgeS004G031082P02LogP1 q11EdgeS004G031082P02LogP2 q11EdgeS004G031082P02LogP1_exact hBridge19
theorem q11EdgeS004G031082P02LogP3_exact : (q11EdgeS004G031082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P02LogP3 := by
  have hBridge1 : q11EdgeS004G031082P02LogP3 = N3.frac (30009781163848765486343009464067608499840202609983544079219974117361) (619235052806265531318093135414932960734176830164155565028035230770305009) := rfl
  have hBridge2 : q11EdgeS004G031082P02LogP2 = N3.frac (965699231200642079225412671982596034184167841) (726502346830323040218213712136963511536024633761) := rfl
  have hBridge3 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt4 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge8 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge10 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge9.trans hBridge8
  have hInt11 : (726502346830323040218213712136963511536024633761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619235052806265531318093135414932960734176830164155565028035230770305009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (965699231200642079225412671982596034184167841 : Int) * (31075701620408220144721 : Int) * (619235052806265531318093135414932960734176830164155565028035230770305009 : Int) = (30009781163848765486343009464067608499840202609983544079219974117361 : Int) * 726502346830323040218213712136963511536024633761 * 852351070176088322495569 := rfl
  have hBridge15 : (q11EdgeS004G031082P02LogP2 * (q11EdgeS004G031082P02LogY ^ 2)) = N3.frac (30009781163848765486343009464067608499840202609983544079219974117361) (619235052806265531318093135414932960734176830164155565028035230770305009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619235052806265531318093135414932960734176830164155565028035230770305009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619235052806265531318093135414932960734176830164155565028035230770305009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30009781163848765486343009464067608499840202609983544079219974117361 : Int) * 619235052806265531318093135414932960734176830164155565028035230770305009 = (30009781163848765486343009464067608499840202609983544079219974117361 : Int) * 619235052806265531318093135414932960734176830164155565028035230770305009 := rfl
  have hBridge19 : (q11EdgeS004G031082P02LogP2 * (q11EdgeS004G031082P02LogY ^ 2)) = q11EdgeS004G031082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 2 q11EdgeS004G031082P02LogP2 q11EdgeS004G031082P02LogP3 q11EdgeS004G031082P02LogP2_exact hBridge19
theorem q11EdgeS004G031082P02LogP4_exact : (q11EdgeS004G031082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P02LogP4 := by
  have hBridge1 : q11EdgeS004G031082P02LogP4 = N3.frac (932575005141511164268701429938393246520478305779326986130779002298680958347802981658601281) (527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121) := rfl
  have hBridge2 : q11EdgeS004G031082P02LogP3 = N3.frac (30009781163848765486343009464067608499840202609983544079219974117361) (619235052806265531318093135414932960734176830164155565028035230770305009) := rfl
  have hBridge3 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt4 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge8 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge10 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge9.trans hBridge8
  have hInt11 : (619235052806265531318093135414932960734176830164155565028035230770305009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30009781163848765486343009464067608499840202609983544079219974117361 : Int) * (31075701620408220144721 : Int) * (527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121 : Int) = (932575005141511164268701429938393246520478305779326986130779002298680958347802981658601281 : Int) * 619235052806265531318093135414932960734176830164155565028035230770305009 * 852351070176088322495569 := rfl
  have hBridge15 : (q11EdgeS004G031082P02LogP3 * (q11EdgeS004G031082P02LogY ^ 2)) = N3.frac (932575005141511164268701429938393246520478305779326986130779002298680958347802981658601281) (527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (932575005141511164268701429938393246520478305779326986130779002298680958347802981658601281 : Int) * 527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121 = (932575005141511164268701429938393246520478305779326986130779002298680958347802981658601281 : Int) * 527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121 := rfl
  have hBridge19 : (q11EdgeS004G031082P02LogP3 * (q11EdgeS004G031082P02LogY ^ 2)) = q11EdgeS004G031082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 3 q11EdgeS004G031082P02LogP3 q11EdgeS004G031082P02LogP4 q11EdgeS004G031082P02LogP3_exact hBridge19
theorem q11EdgeS004G031082P02LogP5_exact : (q11EdgeS004G031082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P02LogP5 := by
  have hBridge1 : q11EdgeS004G031082P02LogP5 = N3.frac (28980422598428262720275026148195250012953677583290285669089344326563390945342809173053173221130844743544255987601) (449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849) := rfl
  have hBridge2 : q11EdgeS004G031082P02LogP4 = N3.frac (932575005141511164268701429938393246520478305779326986130779002298680958347802981658601281) (527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121) := rfl
  have hBridge3 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt4 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge8 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge10 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge9.trans hBridge8
  have hInt11 : (527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (932575005141511164268701429938393246520478305779326986130779002298680958347802981658601281 : Int) * (31075701620408220144721 : Int) * (449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849 : Int) = (28980422598428262720275026148195250012953677583290285669089344326563390945342809173053173221130844743544255987601 : Int) * 527805659949966990002205578710962674604754022582242269991060824485135414596113797740614181005121 * 852351070176088322495569 := rfl
  have hBridge15 : (q11EdgeS004G031082P02LogP4 * (q11EdgeS004G031082P02LogY ^ 2)) = N3.frac (28980422598428262720275026148195250012953677583290285669089344326563390945342809173053173221130844743544255987601) (449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28980422598428262720275026148195250012953677583290285669089344326563390945342809173053173221130844743544255987601 : Int) * 449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849 = (28980422598428262720275026148195250012953677583290285669089344326563390945342809173053173221130844743544255987601 : Int) * 449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849 := rfl
  have hBridge19 : (q11EdgeS004G031082P02LogP4 * (q11EdgeS004G031082P02LogY ^ 2)) = q11EdgeS004G031082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 4 q11EdgeS004G031082P02LogP4 q11EdgeS004G031082P02LogP5 q11EdgeS004G031082P02LogP4_exact hBridge19
theorem q11EdgeS004G031082P02LogP6_exact : (q11EdgeS004G031082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P02LogP6 := by
  have hBridge1 : q11EdgeS004G031082P02LogP6 = N3.frac (900586965502092165577442361193820771218987943613264342684902455360912861490151574210687697975616862934685035512073713923346751001604321) (383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081) := rfl
  have hBridge2 : q11EdgeS004G031082P02LogP5 = N3.frac (28980422598428262720275026148195250012953677583290285669089344326563390945342809173053173221130844743544255987601) (449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849) := rfl
  have hBridge3 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hInt4 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge8 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge10 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge9.trans hBridge8
  have hInt11 : (449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28980422598428262720275026148195250012953677583290285669089344326563390945342809173053173221130844743544255987601 : Int) * (31075701620408220144721 : Int) * (383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081 : Int) = (900586965502092165577442361193820771218987943613264342684902455360912861490151574210687697975616862934685035512073713923346751001604321 : Int) * 449875719103350923657315641694882604352079275046774572576570078722243444806615244174254138278062220844584459363488808849 * 852351070176088322495569 := rfl
  have hBridge15 : (q11EdgeS004G031082P02LogP5 * (q11EdgeS004G031082P02LogY ^ 2)) = N3.frac (900586965502092165577442361193820771218987943613264342684902455360912861490151574210687697975616862934685035512073713923346751001604321) (383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (900586965502092165577442361193820771218987943613264342684902455360912861490151574210687697975616862934685035512073713923346751001604321 : Int) * 383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081 = (900586965502092165577442361193820771218987943613264342684902455360912861490151574210687697975616862934685035512073713923346751001604321 : Int) * 383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081 := rfl
  have hBridge19 : (q11EdgeS004G031082P02LogP5 * (q11EdgeS004G031082P02LogY ^ 2)) = q11EdgeS004G031082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02LogY ^ 2) 5 q11EdgeS004G031082P02LogP5 q11EdgeS004G031082P02LogP6 q11EdgeS004G031082P02LogP5_exact hBridge19
def q11EdgeS004G031082P02LogPositive : QI := ⟨((1099143651839 : Rat) / 1099511627776), ((1099143653889 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082P02LogPositive_exact : logPos q11EdgeS004G031082P02LogArgument q11EdgeS004G031082P02LogK = q11EdgeS004G031082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P02LogArgument q11EdgeS004G031082P02LogK q11EdgeS004G031082P02LogDown q11EdgeS004G031082P02LogUp q11EdgeS004G031082P02LogY q11EdgeS004G031082P02LogH0 q11EdgeS004G031082P02LogP6 q11EdgeS004G031082P02LogPositive
    q11EdgeS004G031082P02LogDown_exact q11EdgeS004G031082P02LogUp_exact q11EdgeS004G031082P02LogY_exact q11EdgeS004G031082P02LogH0_exact q11EdgeS004G031082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P02LogDown = N3.frac (373472798199) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G031082P02LogUp = N3.frac (746945596399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P02LogY = N3.frac (-176283015689) (923228612087) := rfl
  have hBridge7 : q11EdgeS004G031082P02LogH0 = N3.frac (143471737715771595148964769464066049087263721783330772728325879823855622563973184591605924944730786556024770579891526839812) (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435) := rfl
  have hBridge8 : q11EdgeS004G031082P02LogP6 = N3.frac (900586965502092165577442361193820771218987943613264342684902455360912861490151574210687697975616862934685035512073713923346751001604321) (383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (373472798199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373472798198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (923228612087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923228612086 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-176283015689 : Int) * 1 < (0 : Int) * 923228612087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176283015688 rfl
  have hBridge16 : q11EdgeS004G031082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082P02LogY) = N3.frac (176283015689) (923228612087) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-176283015689) (923228612087))
  have hInt18 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-176283015689 : Int) * (143471737715771595148964769464066049087263721783330772728325879823855622563973184591605924944730786556024770579891526839812 : Int) * (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 : Int) = (-25291630590677457130385512747542223452982354797211429667543964407693469268915747305537360324737333704337024909607643653820743385810468 : Int) * 923228612087 * 141710851517555540952054427133888020370904971639733990361619574797506685114083801914890053557589599566044104699498974787435 := rfl
  have hBridge22 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0) = N3.frac (-25291630590677457130385512747542223452982354797211429667543964407693469268915747305537360324737333704337024909607643653820743385810468) (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25291630590677457130385512747542223452982354797211429667543964407693469268915747305537360324737333704337024909607643653820743385810468 : Int) * (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 : Int) = (-50583261181354914260771025495084446905964709594422859335087928815386938537831494611074720649474667408674049819215287307641486771620936 : Int) * 1 * 130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) = N3.frac (-50583261181354914260771025495084446905964709594422859335087928815386938537831494611074720649474667408674049819215287307641486771620936) (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354013904499489696938790902533175755303297980052476062349561787580482211191391114996897928349242117075914699898764386440665966121001585852411316860870209047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176283015689 : Int) * (900586965502092165577442361193820771218987943613264342684902455360912861490151574210687697975616862934685035512073713923346751001604321 : Int) * (354013904499489696938790902533175755303297980052476062349561787580482211191391114996897928349242117075914699898764386440665966121001585852411316860870209047 : Int) = (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169 : Int) * 923228612087 * 383452050623978461073198169490665129600218795837381421094550743781818902816210456064036735758868488214588762576278522113794426788303946890490081 := rfl
  have hBridge32 : ((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) = N3.frac (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169) (354013904499489696938790902533175755303297980052476062349561787580482211191391114996897928349242117075914699898764386440665966121001585852411316860870209047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (923228612087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-176283015689 : Int) * (-176283015689 : Int) * (852351070176088322495569 : Int) = (31075701620408220144721 : Int) * 923228612087 * 923228612087 := rfl
  have hBridge37 : (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) = N3.frac (31075701620408220144721) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082P02LogY ^ 2) = (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogY) := pow_two q11EdgeS004G031082P02LogY
  have hBridge39 : (q11EdgeS004G031082P02LogY ^ 2) = N3.frac (31075701620408220144721) (852351070176088322495569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 852351070176088322495569 - (31075701620408220144721 : Int) * 1) * (852351070176088322495569 : Int) = (821275368555680102350848 : Int) * 1 * 852351070176088322495569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2)) = N3.frac (821275368555680102350848) (852351070176088322495569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (354013904499489696938790902533175755303297980052476062349561787580482211191391114996897928349242117075914699898764386440665966121001585852411316860870209047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (852351070176088322495569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (341106980521053118828175767368440774142221402162352732478871966261270589642478357665270773154284756509482534040408145071157540378186833833497200035914317824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (821275368555680102350848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169 : Int) * 852351070176088322495569 * (341106980521053118828175767368440774142221402162352732478871966261270589642478357665270773154284756509482534040408145071157540378186833833497200035914317824 : Int) = (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169 : Int) * 354013904499489696938790902533175755303297980052476062349561787580482211191391114996897928349242117075914699898764386440665966121001585852411316860870209047 * (821275368555680102350848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))) = N3.frac (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169) (341106980521053118828175767368440774142221402162352732478871966261270589642478357665270773154284756509482534040408145071157540378186833833497200035914317824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (341106980521053118828175767368440774142221402162352732478871966261270589642478357665270773154284756509482534040408145071157540378186833833497200035914317824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169 : Int) * (170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912 : Int) = (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169 : Int) * 1 * 341106980521053118828175767368440774142221402162352732478871966261270589642478357665270773154284756509482534040408145071157540378186833833497200035914317824 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2)))) = N3.frac (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169) (170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G031082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G031082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G031082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((746945596399 : Int) * 549755813888 - (373472798199 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G031082P02LogUp - q11EdgeS004G031082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746945596398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (373472798199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (746945596398 : Int) = (1 : Int) * 1099511627776 * (373472798199 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082P02LogUp - q11EdgeS004G031082P02LogDown) / q11EdgeS004G031082P02LogDown) = N3.frac (1) (746945596398) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-50583261181354914260771025495084446905964709594422859335087928815386938537831494611074720649474667408674049819215287307641486771620936 : Int) * 170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912 - (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169 : Int) * 130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845) * (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) = (-6923797761580523497505683773747848425811259899743715590449579439094843822649825446522048835819934562334124183727866085582432779761700476921617515327240870033 : Int) * 130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 * 170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) = N3.frac (-6923797761580523497505683773747848425811259899743715590449579439094843822649825446522048835819934562334124183727866085582432779761700476921617515327240870033) (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6923797761580523497505683773747848425811259899743715590449579439094843822649825446522048835819934562334124183727866085582432779761700476921617515327240870033 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760) * (1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 : Int) = (1707279503751307739333758462650903057650490753298454401970615840847639225139264523342080892244480000411804941127133694441212279750645623547832298645084442682692038085776959 : Int) * 17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) + ((q11EdgeS004G031082P02LogK : Rat) * L2.lo)) = N3.frac (1707279503751307739333758462650903057650490753298454401970615840847639225139264523342080892244480000411804941127133694441212279750645623547832298645084442682692038085776959) (1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-50583261181354914260771025495084446905964709594422859335087928815386938537831494611074720649474667408674049819215287307641486771620936 : Int) * 170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912 + (158758186168914214986812257502823511782650931318678925470026931921822424119430273875570707253714960988168044697448412660473833050202990983013192169 : Int) * 130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845) * (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) = (-6923797728241304402033698626517274350218322425387020013527005090389188119067116381441691321950086039053982376212576699118266121062195536378989408894470514543 : Int) * 130831512764219739788101699374103310371106579923119708503436275273793180965979731698492177045174542732504996274746952697283020896726845 * 170553490260526559414087883684220387071110701081176366239435983130635294821239178832635386577142378254741267020204072535578770189093416916748600017957158912 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) = N3.frac (-6923797728241304402033698626517274350218322425387020013527005090389188119067116381441691321950086039053982376212576699118266121062195536378989408894470514543) (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746945596398 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6923797728241304402033698626517274350218322425387020013527005090389188119067116381441691321950086039053982376212576699118266121062195536378989408894470514543 : Int) * 746945596398 + (1 : Int) * 17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760) * (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) = (-6923797728217329273773067998619779874752347070192599090472062825117068144414487254695379102803680559249358735651601192551582814715081315032534949471739373423 : Int) * 17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 * 746945596398 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) + ((q11EdgeS004G031082P02LogUp - q11EdgeS004G031082P02LogDown) / q11EdgeS004G031082P02LogDown)) = N3.frac (-6923797728217329273773067998619779874752347070192599090472062825117068144414487254695379102803680559249358735651601192551582814715081315032534949471739373423) (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6923797728217329273773067998619779874752347070192599090472062825117068144414487254695379102803680559249358735651601192551582814715081315032534949471739373423 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760) * (1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 : Int) = (1707279506933069883781889261761580693657405968325767899634347402623306674627486621528965118559855731941004434464523143795798464359187304562995158332432914721201140526016961 : Int) * 17908116477355288738479227786843140642466623613523518455140778228716705956230113777426715590599949716747833037121427616235770869854808776258603001885501685760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) + ((q11EdgeS004G031082P02LogUp - q11EdgeS004G031082P02LogDown) / q11EdgeS004G031082P02LogDown)) + ((q11EdgeS004G031082P02LogK : Rat) * L2.hi)) = N3.frac (1707279506933069883781889261761580693657405968325767899634347402623306674627486621528965118559855731941004434464523143795798464359187304562995158332432914721201140526016961) (1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1099143651839 : Int) * 1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 ≤ (1707279503751307739333758462650903057650490753298454401970615840847639225139264523342080892244480000411804941127133694441212279750645623547832298645084442682692038085776959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1471236773057494644875917087409436713453257046658887701445482102670315881551896844124394911808611593398454256485968686479155738200380037315871342798031057407611303765213184 rfl
  have hInt115 : (1707279503751307739333758462650903057650490753298454401970615840847639225139264523342080892244480000411804941127133694441212279750645623547832298645084442682692038085776959 : Int) * 1099511627776 < ((1099143651839 : Int)+1) * 1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236614300909036034681809561573864510536861324686967864115886670667687845047807304876413383498543035045057042372810039739618186613349132172902289431344942592388696234786815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) + ((q11EdgeS004G031082P02LogK : Rat) * L2.lo))) = N3.frac (1099143651839) 1099511627776 := root129_rdn_cert (1099143651839 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1099143653889 : Int)-1) * 1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 < (1707279506933069883781889261761580693657405968325767899634347402623306674627486621528965118559855731941004434464523143795798464359187304562995158332432914721201140526016961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468860853856868361834834068988205624803234275506296432471683868754017396433269471145343138165678506271343117157727114030284841394383747394307829214171237668629666894708735 rfl
  have hInt119 : (1707279506933069883781889261761580693657405968325767899634347402623306674627486621528965118559855731941004434464523143795798464359187304562995158332432914721201140526016961 : Int) * 1099511627776 ≤ (1099143653889 : Int) * 1707851073966530679557726648983301223990118371345855565561368773338003726599704149000808295307154628443511298858778726218773924813729169488773632229376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1238990220109662317722892579995095599186884095839559133089684904583986330166434677855465157141476122172168181701051612188489083419345422094465803015204762331370333105291264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) + ((q11EdgeS004G031082P02LogUp - q11EdgeS004G031082P02LogDown) / q11EdgeS004G031082P02LogDown)) + ((q11EdgeS004G031082P02LogK : Rat) * L2.hi))) = N3.frac (1099143653889) 1099511627776 := root129_rup_cert (1099143653889 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082P02LogPositive.lo = N3.frac (1099143651839) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G031082P02LogPositive.hi = N3.frac (1099143653889) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1099143651839 : Int) * 1099511627776 = (1099143651839 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) + ((q11EdgeS004G031082P02LogK : Rat) * L2.lo))) = q11EdgeS004G031082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1099143653889 : Int) * 1099511627776 = (1099143653889 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082P02LogY * q11EdgeS004G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P02LogY) * q11EdgeS004G031082P02LogP6) / ((1 : Rat) - (q11EdgeS004G031082P02LogY ^ 2))))) + ((q11EdgeS004G031082P02LogUp - q11EdgeS004G031082P02LogDown) / q11EdgeS004G031082P02LogDown)) + ((q11EdgeS004G031082P02LogK : Rat) * L2.hi))) = q11EdgeS004G031082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082P02LogValue : QI := ⟨((1099143651839 : Rat) / 1099511627776), ((1099143653889 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082P02LogValue_exact : logI q11EdgeS004G031082P02LogArgument = q11EdgeS004G031082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P02LogArgument q11EdgeS004G031082P02LogK q11EdgeS004G031082P02LogPositive q11EdgeS004G031082P02LogValue q11EdgeS004G031082P02LogK_exact q11EdgeS004G031082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P02LogArgument = N3.frac (110844560478099346720871067537264367146586601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (110844560478099346720871067537264367146586601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110844560478099346720871067537264367146586600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P02LogPositive.lo = N3.frac (1099143651839) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082P02LogPositive.hi = N3.frac (1099143653889) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G031082P02LogValue.lo = N3.frac (1099143651839) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082P02LogValue.hi = N3.frac (1099143653889) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099143651839 : Int) * 1099511627776 = (1099143651839 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082P02LogPositive.lo = q11EdgeS004G031082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1099143653889 : Int) * 1099511627776 = (1099143653889 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G031082P02LogPositive.hi = q11EdgeS004G031082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P02AtanMagnitude : Rat := ((8630309254865966848301 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082P02AtanReduced : Rat := ((6030117962650000000000 : Rat) / 8630309254865966848301)
def q11EdgeS004G031082P02AtanRatio : Rat := ((-1770455913997900544903 : Rat) / 52611590907413867393204)
def q11EdgeS004G031082P02AtanDown : Rat := ((-37000152065 : Rat) / 1099511627776)
def q11EdgeS004G031082P02AtanUp : Rat := ((-36132961 : Rat) / 1073741824)
def q11EdgeS004G031082P02AtanIndex : Nat := 3
theorem q11EdgeS004G031082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P02AtanArgument = q11EdgeS004G031082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P02AtanArgument = N3.frac (8630309254865966848301) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (8630309254865966848301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8630309254865966848301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P02AtanMagnitude = N3.frac (8630309254865966848301) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8630309254865966848301 : Int) * 6030117962650000000000 = (8630309254865966848301 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P02AtanArgument = q11EdgeS004G031082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P02AtanMagnitude = q11EdgeS004G031082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P02AtanMagnitude = N3.frac (8630309254865966848301) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (8630309254865966848301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2600191292215966848300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (8630309254865966848301 : Int) = (6030117962650000000000 : Int) * 1 * (8630309254865966848301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082P02AtanMagnitude) = N3.frac (6030117962650000000000) (8630309254865966848301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082P02AtanReduced = N3.frac (6030117962650000000000) (8630309254865966848301) := rfl
  have hInt14 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 8630309254865966848301 = (6030117962650000000000 : Int) * 8630309254865966848301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082P02AtanMagnitude) = q11EdgeS004G031082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082P02AtanIndex_exact : atIdx q11EdgeS004G031082P02AtanReduced = q11EdgeS004G031082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P02AtanReduced = N3.frac (6030117962650000000000) (8630309254865966848301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8630309254865966848301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8630309254865966848300 rfl
  have hInt12 : (1 : Int) * 8630309254865966848301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39610634446334033151699 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8630309254865966848301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8630309254865966848300 rfl
  have hInt24 : (3 : Int) * 8630309254865966848301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22350015936602099455097 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (8630309254865966848301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8630309254865966848300 rfl
  have hInt36 : (5 : Int) * 8630309254865966848301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5089397426870165758495 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G031082P02AtanIndex]
theorem q11EdgeS004G031082P02AtanRatio_exact : (q11EdgeS004G031082P02AtanReduced - (q11EdgeS004G031082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P02AtanReduced * ((q11EdgeS004G031082P02AtanIndex : Rat) / 4)) = q11EdgeS004G031082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P02AtanReduced = N3.frac (6030117962650000000000) (8630309254865966848301) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G031082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34521237019463867393204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 4 - (3 : Int) * 8630309254865966848301) * (34521237019463867393204 : Int) = (-1770455913997900544903 : Int) * 8630309254865966848301 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082P02AtanReduced - ((q11EdgeS004G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1770455913997900544903) (34521237019463867393204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (3 : Int) * (8630309254865966848301 : Int) = (4522588471987500000000 : Int) * 8630309254865966848301 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082P02AtanReduced * ((q11EdgeS004G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4522588471987500000000) (8630309254865966848301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8630309254865966848301 + (4522588471987500000000 : Int) * 1) * (8630309254865966848301 : Int) = (13152897726853466848301 : Int) * 1 * 8630309254865966848301 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P02AtanReduced * ((q11EdgeS004G031082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13152897726853466848301) (8630309254865966848301) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34521237019463867393204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8630309254865966848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52611590907413867393204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13152897726853466848301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1770455913997900544903 : Int) * 8630309254865966848301 * (52611590907413867393204 : Int) = (-1770455913997900544903 : Int) * 34521237019463867393204 * (13152897726853466848301 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P02AtanReduced - ((q11EdgeS004G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P02AtanReduced * ((q11EdgeS004G031082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1770455913997900544903) (52611590907413867393204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P02AtanRatio = N3.frac (-1770455913997900544903) (52611590907413867393204) := rfl
  have hInt35 : (52611590907413867393204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (52611590907413867393204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1770455913997900544903 : Int) * 52611590907413867393204 = (-1770455913997900544903 : Int) * 52611590907413867393204 := rfl
  have hBridge38 : ((q11EdgeS004G031082P02AtanReduced - ((q11EdgeS004G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P02AtanReduced * ((q11EdgeS004G031082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P02AtanDown_exact : rdn q11EdgeS004G031082P02AtanRatio = q11EdgeS004G031082P02AtanDown := by
  have hBridge1 : q11EdgeS004G031082P02AtanRatio = N3.frac (-1770455913997900544903) (52611590907413867393204) := rfl
  have hInt2 : 0 < (52611590907413867393204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-37000152065 : Int) * 52611590907413867393204 ≤ (-1770455913997900544903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50406937465438237540532 rfl
  have hInt4 : (-1770455913997900544903 : Int) * 1099511627776 < ((-37000152065 : Int)+1) * 52611590907413867393204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2204653441975629852671 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P02AtanRatio) = N3.frac (-37000152065) 1099511627776 := root129_rdn_cert (-37000152065 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-37000152065 : Int) * 1099511627776 = (-37000152065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P02AtanRatio) = q11EdgeS004G031082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P02AtanUp_exact : rup q11EdgeS004G031082P02AtanRatio = q11EdgeS004G031082P02AtanUp := by
  have hBridge1 : q11EdgeS004G031082P02AtanRatio = N3.frac (-1770455913997900544903) (52611590907413867393204) := rfl
  have hInt2 : 0 < (52611590907413867393204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-37000152064 : Int)-1) * 52611590907413867393204 < (-1770455913997900544903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50406937465438237540531 rfl
  have hInt4 : (-1770455913997900544903 : Int) * 1099511627776 ≤ (-37000152064 : Int) * 52611590907413867393204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2204653441975629852672 rfl
  have hBridge5 : (rup q11EdgeS004G031082P02AtanRatio) = N3.frac (-37000152064) 1099511627776 := root129_rup_cert (-37000152064 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P02AtanUp = N3.frac (-36132961) (1073741824) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-37000152064 : Int) * 1073741824 = (-36132961 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P02AtanRatio) = q11EdgeS004G031082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P02AtanH0 : Rat := ((1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G031082P02AtanH1 : Rat := ((493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G031082P02AtanH2 : Rat := ((1223435485367529407389966619976920411727133385681332794735741061843096925893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G031082P02AtanH3 : Rat := ((144561342624924687122010893408057869560165280116799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G031082P02AtanH4 : Rat := ((13285862914485422807889911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P02AtanP1 : Rat := ((1369011252833123764225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082P02AtanP2 : Rat := ((1874191810383719119759335325916433389850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082P02AtanP3 : Rat := ((2565789678382995648504617107929685545225524407771329610468890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082P02AtanP4 : Rat := ((3512594942109402563333951240621399533486210509898446850884752229689357624759812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082P02AtanP5 : Rat := ((4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082P02AtanP6 : Rat := ((6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082P02AtanH6_exact : hsum (-q11EdgeS004G031082P02AtanDown ^ 2) 6 0 = q11EdgeS004G031082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge8 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (-1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P02AtanH5_exact : hsum (-q11EdgeS004G031082P02AtanDown ^ 2) 5 1 = q11EdgeS004G031082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge8 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (-1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1369011252833123764225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH6)) = q11EdgeS004G031082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P02AtanDown ^ 2) 5 0 q11EdgeS004G031082P02AtanH6 q11EdgeS004G031082P02AtanH5 q11EdgeS004G031082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_34cc9752c8209f77 : q11EdgeS004G031082P02AtanH4 = N3.frac (13285862914485422807889911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanH4_exact : hsum (-q11EdgeS004G031082P02AtanDown ^ 2) 4 2 = q11EdgeS004G031082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge8 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (-1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P02AtanH4 = N3.frac (13285862914485422807889911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34cc9752c8209f77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1369011252833123764225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1369011252833123764225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH5) = N3.frac (-1369011252833123764225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1369011252833123764225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285862914485422807889911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH5)) = N3.frac (13285862914485422807889911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285862914485422807889911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285862914485422807889911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH5)) = q11EdgeS004G031082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P02AtanDown ^ 2) 4 1 q11EdgeS004G031082P02AtanH5 q11EdgeS004G031082P02AtanH4 q11EdgeS004G031082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d78862c31e918a1 : q11EdgeS004G031082P02AtanH3 = N3.frac (144561342624924687122010893408057869560165280116799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanH3_exact : hsum (-q11EdgeS004G031082P02AtanDown ^ 2) 3 3 = q11EdgeS004G031082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge8 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (-1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P02AtanH3 = N3.frac (144561342624924687122010893408057869560165280116799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d78862c31e918a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P02AtanH4 = N3.frac (13285862914485422807889911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34cc9752c8209f77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1369011252833123764225 : Int) * (13285862914485422807889911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-18188495833528825736272147264878483681720233975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH4) = N3.frac (-18188495833528825736272147264878483681720233975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-18188495833528825736272147264878483681720233975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144561342624924687122010893408057869560165280116799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH4)) = N3.frac (144561342624924687122010893408057869560165280116799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144561342624924687122010893408057869560165280116799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144561342624924687122010893408057869560165280116799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH4)) = q11EdgeS004G031082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P02AtanDown ^ 2) 3 2 q11EdgeS004G031082P02AtanH4 q11EdgeS004G031082P02AtanH3 q11EdgeS004G031082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e6c965cc3c0c583 : q11EdgeS004G031082P02AtanH2 = N3.frac (1223435485367529407389966619976920411727133385681332794735741061843096925893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanH2_exact : hsum (-q11EdgeS004G031082P02AtanDown ^ 2) 2 4 = q11EdgeS004G031082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge8 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (-1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P02AtanH2 = N3.frac (1223435485367529407389966619976920411727133385681332794735741061843096925893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e6c965cc3c0c583
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P02AtanH3 = N3.frac (144561342624924687122010893408057869560165280116799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d78862c31e918a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1369011252833123764225 : Int) * (144561342624924687122010893408057869560165280116799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-197906104778186602251709607584423948262590970694228648506407130537715775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH3) = N3.frac (-197906104778186602251709607584423948262590970694228648506407130537715775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-197906104778186602251709607584423948262590970694228648506407130537715775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223435485367529407389966619976920411727133385681332794735741061843096925893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH3)) = N3.frac (1223435485367529407389966619976920411727133385681332794735741061843096925893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223435485367529407389966619976920411727133385681332794735741061843096925893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223435485367529407389966619976920411727133385681332794735741061843096925893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH3)) = q11EdgeS004G031082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P02AtanDown ^ 2) 2 3 q11EdgeS004G031082P02AtanH3 q11EdgeS004G031082P02AtanH2 q11EdgeS004G031082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_11ad21208ca0df66 : q11EdgeS004G031082P02AtanH1 = N3.frac (493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanH1_exact : hsum (-q11EdgeS004G031082P02AtanDown ^ 2) 1 5 = q11EdgeS004G031082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge8 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (-1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P02AtanH1 = N3.frac (493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11ad21208ca0df66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P02AtanH2 = N3.frac (1223435485367529407389966619976920411727133385681332794735741061843096925893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e6c965cc3c0c583
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1369011252833123764225 : Int) * (1223435485367529407389966619976920411727133385681332794735741061843096925893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-334979389316700458202718452425184909379038074948789296439467314897361481532349315053500405915585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH2) = N3.frac (-334979389316700458202718452425184909379038074948789296439467314897361481532349315053500405915585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-334979389316700458202718452425184909379038074948789296439467314897361481532349315053500405915585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH2)) = N3.frac (493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH2)) = q11EdgeS004G031082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P02AtanDown ^ 2) 1 4 q11EdgeS004G031082P02AtanH2 q11EdgeS004G031082P02AtanH1 q11EdgeS004G031082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_643447f097b1ada8 : q11EdgeS004G031082P02AtanH0 = N3.frac (1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanH0_exact : hsum (-q11EdgeS004G031082P02AtanDown ^ 2) 0 6 = q11EdgeS004G031082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge8 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (-1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P02AtanH0 = N3.frac (1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_643447f097b1ada8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P02AtanH1 = N3.frac (493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11ad21208ca0df66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1369011252833123764225 : Int) * (493078025908413528575047295672741353563845706589438000561327144092035395173795617740250741676433471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-675029365993360663089712828232511826092895902918763921065736649969932312822818194503822081788949651229234032332302374975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH1) = N3.frac (-675029365993360663089712828232511826092895902918763921065736649969932312822818194503822081788949651229234032332302374975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-675029365993360663089712828232511826092895902918763921065736649969932312822818194503822081788949651229234032332302374975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH1)) = N3.frac (1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P02AtanDown ^ 2)) * q11EdgeS004G031082P02AtanH1)) = q11EdgeS004G031082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P02AtanDown ^ 2) 0 5 q11EdgeS004G031082P02AtanH1 q11EdgeS004G031082P02AtanH0 q11EdgeS004G031082P02AtanH1_exact hBridge33
theorem q11EdgeS004G031082P02AtanP0_exact : (q11EdgeS004G031082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16afe87330c82eaf : q11EdgeS004G031082P02AtanP1 = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanP1_exact : (q11EdgeS004G031082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P02AtanP1 = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16afe87330c82eaf
  have hBridge2 : q11EdgeS004G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge10 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1369011252833123764225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P02AtanP0 * (q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1369011252833123764225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1369011252833123764225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P02AtanP0 * (q11EdgeS004G031082P02AtanDown ^ 2)) = q11EdgeS004G031082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02AtanDown ^ 2) 0 q11EdgeS004G031082P02AtanP0 q11EdgeS004G031082P02AtanP1 q11EdgeS004G031082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4751ebbf7ec4e40 : q11EdgeS004G031082P02AtanP2 = N3.frac (1874191810383719119759335325916433389850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanP2_exact : (q11EdgeS004G031082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P02AtanP2 = N3.frac (1874191810383719119759335325916433389850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4751ebbf7ec4e40
  have hBridge2 : q11EdgeS004G031082P02AtanP1 = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16afe87330c82eaf
  have hBridge3 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge10 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1369011252833123764225 : Int) * (1369011252833123764225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1874191810383719119759335325916433389850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P02AtanP1 * (q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (1874191810383719119759335325916433389850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1874191810383719119759335325916433389850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1874191810383719119759335325916433389850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P02AtanP1 * (q11EdgeS004G031082P02AtanDown ^ 2)) = q11EdgeS004G031082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02AtanDown ^ 2) 1 q11EdgeS004G031082P02AtanP1 q11EdgeS004G031082P02AtanP2 q11EdgeS004G031082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_502c2b123222ff24 : q11EdgeS004G031082P02AtanP3 = N3.frac (2565789678382995648504617107929685545225524407771329610468890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanP3_exact : (q11EdgeS004G031082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P02AtanP3 = N3.frac (2565789678382995648504617107929685545225524407771329610468890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_502c2b123222ff24
  have hBridge2 : q11EdgeS004G031082P02AtanP2 = N3.frac (1874191810383719119759335325916433389850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4751ebbf7ec4e40
  have hBridge3 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge10 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1874191810383719119759335325916433389850625 : Int) * (1369011252833123764225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2565789678382995648504617107929685545225524407771329610468890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P02AtanP2 * (q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (2565789678382995648504617107929685545225524407771329610468890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2565789678382995648504617107929685545225524407771329610468890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2565789678382995648504617107929685545225524407771329610468890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P02AtanP2 * (q11EdgeS004G031082P02AtanDown ^ 2)) = q11EdgeS004G031082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02AtanDown ^ 2) 2 q11EdgeS004G031082P02AtanP2 q11EdgeS004G031082P02AtanP3 q11EdgeS004G031082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf76b9f080ddd86b : q11EdgeS004G031082P02AtanP4 = N3.frac (3512594942109402563333951240621399533486210509898446850884752229689357624759812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanP4_exact : (q11EdgeS004G031082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P02AtanP4 = N3.frac (3512594942109402563333951240621399533486210509898446850884752229689357624759812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf76b9f080ddd86b
  have hBridge2 : q11EdgeS004G031082P02AtanP3 = N3.frac (2565789678382995648504617107929685545225524407771329610468890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_502c2b123222ff24
  have hBridge3 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge10 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2565789678382995648504617107929685545225524407771329610468890625 : Int) * (1369011252833123764225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3512594942109402563333951240621399533486210509898446850884752229689357624759812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P02AtanP3 * (q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (3512594942109402563333951240621399533486210509898446850884752229689357624759812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3512594942109402563333951240621399533486210509898446850884752229689357624759812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3512594942109402563333951240621399533486210509898446850884752229689357624759812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P02AtanP3 * (q11EdgeS004G031082P02AtanDown ^ 2)) = q11EdgeS004G031082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02AtanDown ^ 2) 3 q11EdgeS004G031082P02AtanP3 q11EdgeS004G031082P02AtanP4 q11EdgeS004G031082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7595e2edd7dac059 : q11EdgeS004G031082P02AtanP5 = N3.frac (4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanP5_exact : (q11EdgeS004G031082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P02AtanP5 = N3.frac (4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7595e2edd7dac059
  have hBridge2 : q11EdgeS004G031082P02AtanP4 = N3.frac (3512594942109402563333951240621399533486210509898446850884752229689357624759812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf76b9f080ddd86b
  have hBridge3 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge10 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3512594942109402563333951240621399533486210509898446850884752229689357624759812890625 : Int) * (1369011252833123764225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P02AtanP4 * (q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P02AtanP4 * (q11EdgeS004G031082P02AtanDown ^ 2)) = q11EdgeS004G031082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02AtanDown ^ 2) 4 q11EdgeS004G031082P02AtanP4 q11EdgeS004G031082P02AtanP5 q11EdgeS004G031082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b3587a4a2f33cc8 : q11EdgeS004G031082P02AtanP6 = N3.frac (6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanP6_exact : (q11EdgeS004G031082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P02AtanP6 = N3.frac (6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b3587a4a2f33cc8
  have hBridge2 : q11EdgeS004G031082P02AtanP5 = N3.frac (4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7595e2edd7dac059
  have hBridge3 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37000152065 : Int) * (-37000152065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1369011252833123764225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P02AtanDown ^ 2) = (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanDown) := pow_two q11EdgeS004G031082P02AtanDown
  have hBridge10 : (q11EdgeS004G031082P02AtanDown ^ 2) = N3.frac (1369011252833123764225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4808782002392487044569703307360700856659282082317321753322542620567021102203437071442370689444178212890625 : Int) * (1369011252833123764225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P02AtanP5 * (q11EdgeS004G031082P02AtanDown ^ 2)) = N3.frac (6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P02AtanP5 * (q11EdgeS004G031082P02AtanDown ^ 2)) = q11EdgeS004G031082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P02AtanDown ^ 2) 5 q11EdgeS004G031082P02AtanP5 q11EdgeS004G031082P02AtanP6 q11EdgeS004G031082P02AtanP5_exact hBridge19
def q11EdgeS004G031082P02AtanSeries : QI := ⟨((-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085 : Rat) / (9009 * 2 ^ 520)), ((-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G031082P02AtanShifted : QI := ⟨((8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082P02AtanPositive : QI := ⟨((14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082P02AtanValue : QI := ⟨((528279034777 : Rat) / 549755813888), ((264139517389 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b51cd53505281e6f : q11EdgeS004G031082P02AtanSeries.lo = N3.frac (-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3a60e99ed18b632 : q11EdgeS004G031082P02AtanSeries.hi = N3.frac (-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanSeries_exact : atser q11EdgeS004G031082P02AtanRatio = q11EdgeS004G031082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P02AtanRatio q11EdgeS004G031082P02AtanDown q11EdgeS004G031082P02AtanUp q11EdgeS004G031082P02AtanH0 q11EdgeS004G031082P02AtanP6 q11EdgeS004G031082P02AtanSeries
    q11EdgeS004G031082P02AtanDown_exact q11EdgeS004G031082P02AtanUp_exact q11EdgeS004G031082P02AtanH0_exact q11EdgeS004G031082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P02AtanDown = N3.frac (-37000152065) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P02AtanUp = N3.frac (-36132961) (1073741824) := rfl
  have hBridge6 : q11EdgeS004G031082P02AtanH0 = N3.frac (1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_643447f097b1ada8
  have hBridge7 : q11EdgeS004G031082P02AtanP6 = N3.frac (6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b3587a4a2f33cc8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-37000152065 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37000152064 rfl
  have hBridge11 : q11EdgeS004G031082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-37000152065 : Int) * (1788824136148234291968462273369854717084393218527733130470581197432698869744848129683840407741346567533851664144781710534593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-66186765055026932184080712298900224519080102523780901247149989313939645783913008548632935459621426186618303608510231466010753442884545 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanH0) = N3.frac (-66186765055026932184080712298900224519080102523780901247149989313939645783913008548632935459621426186618303608510231466010753442884545) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G031082P02AtanDown) = N3.frac (37000152065) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-37000152065) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (37000152065 : Int) * (6583276673696716247450811088509870460192375548468566961509232642854372117632739868441269278097055718288059296047670918212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (243582238012745886846836178882453381280569424446924755448476609687073604002507442954915057811203835405435995427500677462955131168212890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G031082P02AtanDown) * q11EdgeS004G031082P02AtanP6) = N3.frac (243582238012745886846836178882453381280569424446924755448476609687073604002507442954915057811203835405435995427500677462955131168212890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (243582238012745886846836178882453381280569424446924755448476609687073604002507442954915057811203835405435995427500677462955131168212890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (243582238012745886846836178882453381280569424446924755448476609687073604002507442954915057811203835405435995427500677462955131168212890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G031082P02AtanDown) * q11EdgeS004G031082P02AtanP6) / (13 : Rat)) = N3.frac (243582238012745886846836178882453381280569424446924755448476609687073604002507442954915057811203835405435995427500677462955131168212890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-66186765055026932184080712298900224519080102523780901247149989313939645783913008548632935459621426186618303608510231466010753442884545 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (243582238012745886846836178882453381280569424446924755448476609687073604002507442954915057811203835405435995427500677462955131168212890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanH0) - (((-q11EdgeS004G031082P02AtanDown) * q11EdgeS004G031082P02AtanP6) / (13 : Rat))) = N3.frac (-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-66186765055026932184080712298900224519080102523780901247149989313939645783913008548632935459621426186618303608510231466010753442884545 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (243582238012745886846836178882453381280569424446924755448476609687073604002507442954915057811203835405435995427500677462955131168212890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1040193559493261300750417596854039507004499724455159018842726233286308995188894057345324756259545789888680310522769647114314916534545674076519829722405930645835 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanH0) + (((-q11EdgeS004G031082P02AtanDown) * q11EdgeS004G031082P02AtanP6) / (13 : Rat))) = N3.frac (-1040193559493261300750417596854039507004499724455159018842726233286308995188894057345324756259545789888680310522769647114314916534545674076519829722405930645835) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36132961 : Int) * 1099511627776 - (-37000152065 : Int) * 1073741824) * (1099511627776 : Int) = (1 : Int) * 1073741824 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G031082P02AtanUp - q11EdgeS004G031082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1040193559493261300750417596854039507004499724455159018842726233286308995188894057345324756259545789888680310522769647114314916534545674076519829722405930645835 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanH0) + (((-q11EdgeS004G031082P02AtanDown) * q11EdgeS004G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P02AtanUp - q11EdgeS004G031082P02AtanDown)) = N3.frac (-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G031082P02AtanSeries.lo = N3.frac (-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b51cd53505281e6f
  have hBridge53 : q11EdgeS004G031082P02AtanSeries.hi = N3.frac (-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3a60e99ed18b632
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanH0) - (((-q11EdgeS004G031082P02AtanDown) * q11EdgeS004G031082P02AtanP6) / (13 : Rat))) = q11EdgeS004G031082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G031082P02AtanDown * q11EdgeS004G031082P02AtanH0) + (((-q11EdgeS004G031082P02AtanDown) * q11EdgeS004G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P02AtanUp - q11EdgeS004G031082P02AtanDown)) = q11EdgeS004G031082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bbcb1b81036c9bf1 : q11EdgeS004G031082P02AtanShifted.lo = N3.frac (8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4ecb4b269e00d91 : q11EdgeS004G031082P02AtanShifted.hi = N3.frac (8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanShifted_exact : atanS q11EdgeS004G031082P02AtanReduced = q11EdgeS004G031082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P02AtanReduced q11EdgeS004G031082P02AtanRatio q11EdgeS004G031082P02AtanIndex q11EdgeS004G031082P02AtanSeries q11EdgeS004G031082P02AtanShifted
    q11EdgeS004G031082P02AtanIndex_exact q11EdgeS004G031082P02AtanRatio_exact q11EdgeS004G031082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P02AtanSeries.lo = N3.frac (-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b51cd53505281e6f
  have hBridge9 : q11EdgeS004G031082P02AtanSeries.hi = N3.frac (-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3a60e99ed18b632
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1040193559493261301088022578739705306174214668386239405297595455569746706240482638371608771407021105824192580649098162986249206197061613040175641521548997052085 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G031082P02AtanSeries.lo) = N3.frac (8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1040193559465137468060620822841522697561293089206669898175457508188218850139629083350297487787881952206181311354590766291842164268880583263625121560081562450251 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G031082P02AtanSeries.hi) = N3.frac (8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P02AtanShifted.lo = N3.frac (8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbcb1b81036c9bf1
  have hBridge21 : q11EdgeS004G031082P02AtanShifted.hi = N3.frac (8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4ecb4b269e00d91
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G031082P02AtanSeries.lo) = q11EdgeS004G031082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G031082P02AtanSeries.hi) = q11EdgeS004G031082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7201c275e18b2fb4 : q11EdgeS004G031082P02AtanPositive.lo = N3.frac (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0d4327edeb9d1fc : q11EdgeS004G031082P02AtanPositive.hi = N3.frac (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P02AtanPositive_exact : atanP q11EdgeS004G031082P02AtanMagnitude = q11EdgeS004G031082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P02AtanMagnitude q11EdgeS004G031082P02AtanReduced q11EdgeS004G031082P02AtanShifted q11EdgeS004G031082P02AtanPositive
    q11EdgeS004G031082P02AtanReduced_exact q11EdgeS004G031082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P02AtanMagnitude = N3.frac (8630309254865966848301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (8630309254865966848301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2600191292215966848300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082P02AtanShifted.lo = N3.frac (8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbcb1b81036c9bf1
  have hBridge24 : q11EdgeS004G031082P02AtanShifted.hi = N3.frac (8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4ecb4b269e00d91
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8992413181935183905585952321316278434845612648792271097295180595577365178634021085127789269329905766625216796832330316709407822256773291160817739511083631034289303654675263801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P02AtanShifted.hi) = N3.frac (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8992413181921773416952641890332620149669308045535553585703589657633418638126956782839155654366014787189869554860424170308335189866348584081131223723762464889018126500879388359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P02AtanShifted.lo) = N3.frac (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082P02AtanPositive.lo = N3.frac (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7201c275e18b2fb4
  have hBridge46 : q11EdgeS004G031082P02AtanPositive.hi = N3.frac (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0d4327edeb9d1fc
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P02AtanShifted.hi) = q11EdgeS004G031082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P02AtanShifted.lo) = q11EdgeS004G031082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082P02AtanValue_exact : atanI q11EdgeS004G031082P02AtanArgument = q11EdgeS004G031082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P02AtanArgument q11EdgeS004G031082P02AtanMagnitude q11EdgeS004G031082P02AtanPositive q11EdgeS004G031082P02AtanValue
    q11EdgeS004G031082P02AtanMagnitude_exact q11EdgeS004G031082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P02AtanArgument = N3.frac (8630309254865966848301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (8630309254865966848301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8630309254865966848301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P02AtanPositive.lo = N3.frac (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7201c275e18b2fb4
  have hBridge10 : q11EdgeS004G031082P02AtanPositive.hi = N3.frac (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0d4327edeb9d1fc
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1056558069554 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5921516540513591242218544764368296126736071443539799596921635584626593073828916848031112357347598291693212650409757894633322234545916483942681516462469099343018649228970819584 rfl
  have hInt13 : (14168959796525313024387016306549120022083820165139655460592601731095251975550680567480816678369981584861460029165522777700821393202958804246286032467531313109195616077470748359 : Int) * 1099511627776 < ((1056558069554 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8823471452754579811255868224991624254423792652861185747305850382962441612075939684440577773534436984192956418242836445227696897565024269066036836063875092656981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P02AtanPositive.lo) = N3.frac (1056558069554) 1099511627776 := root129_rdn_cert (1056558069554 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1056558069556 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5921516814789546485185670190036144048257570456927317622537346910693163731721418015917292935435625470349624136827172714568214227919054585837277066618335611177612876039151681535 rfl
  have hInt17 : (14168959796538723513094051677499119162527496833343172574089991989521203442778882299607395466763396846959165721791839100481324870936646483025277643915407183019510384993898344761 : Int) * 1099511627776 ≤ (1056558069556 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8823471178478624568288742799323776332902293639473667721690139056895870954183438516554397195446409805536544931825421625292804904191886167171441285908008580822387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G031082P02AtanPositive.hi) = N3.frac (1056558069556) 1099511627776 := root129_rup_cert (1056558069556 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P02AtanValue.lo = N3.frac (528279034777) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G031082P02AtanValue.hi = N3.frac (264139517389) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1056558069554 : Int) * 549755813888 = (528279034777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P02AtanPositive.lo) = q11EdgeS004G031082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1056558069556 : Int) * 274877906944 = (264139517389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P02AtanPositive.hi) = q11EdgeS004G031082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P02 : EV := ⟨⟨((254434430501 : Rat) / 1099511627776), ((254434431889 : Rat) / 1099511627776)⟩, ⟨((1099143651839 : Rat) / 2199023255552), ((1099143653889 : Rat) / 2199023255552)⟩, ⟨((528279034777 : Rat) / 549755813888), ((264139517389 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G031082P02AtU_exact : edge q11EdgeS004G031082P02U q11EdgeS004G031082Y = q11EdgeS004G031082P02 := by
  refine q11Edge082_exact q11EdgeS004G031082P02U q11EdgeS004G031082Y q11EdgeS004G031082P02LogArgument q11EdgeS004G031082P02AtanArgument q11EdgeS004G031082P02LogValue q11EdgeS004G031082P02AtanValue q11EdgeS004G031082P02
    q11EdgeS004G031082P02LogArgument_exact q11EdgeS004G031082P02AtanArgument_exact q11EdgeS004G031082P02LogValue_exact q11EdgeS004G031082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P02U = N3.frac (8630309254865966848301) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (8630309254865966848301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8630309254865966848301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P02LogValue.lo = N3.frac (1099143651839) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082P02LogValue.hi = N3.frac (1099143653889) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1099143651839 : Int) * (2199023255552 : Int) = (1099143651839 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.lo) = N3.frac (1099143651839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1099143653889 : Int) * (2199023255552 : Int) = (1099143653889 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.hi) = N3.frac (1099143653889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P02AtanValue.lo = N3.frac (528279034777) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G031082P02AtanValue.hi = N3.frac (264139517389) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1099143651839 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1099879603713 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1099879603713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8630309254865966848301 : Int) * (-1099879603713 : Int) * (14044699356606124705999738634240000 : Int) = (-9492301123162615934039899467341613 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.lo) - (1 : Rat))) = N3.frac (-9492301123162615934039899467341613) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (422016206628789804867780608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (528279034777 : Int) * (422016206628789804867780608 : Int) = (382882800108196122245078125 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P02AtanValue.lo) = N3.frac (382882800108196122245078125) (422016206628789804867780608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (422016206628789804867780608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9492301123162615934039899467341613 : Int) * 422016206628789804867780608 + (382882800108196122245078125 : Int) * 14044699356606124705999738634240000) * (14044699356606124705999738634240000 : Int) = (3250038464438151014276300532658387 : Int) * 14044699356606124705999738634240000 * 422016206628789804867780608 := rfl
  have hBridge57 : ((q11EdgeS004G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P02AtanValue.lo)) = N3.frac (3250038464438151014276300532658387) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1099143653889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1099879601663 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1099879601663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8630309254865966848301 : Int) * (-1099879601663 : Int) * (14044699356606124705999738634240000 : Int) = (-9492301105470481961564667428324563 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.hi) - (1 : Rat))) = N3.frac (-9492301105470481961564667428324563) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (264139517389 : Int) * (2743105343087133731640573952 : Int) = (2488738200707985824251328125 : Int) * 1277357965282692449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P02AtanValue.hi) = N3.frac (2488738200707985824251328125) (2743105343087133731640573952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1080361488969701900461518356480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9492301105470481961564667428324563 : Int) * 2743105343087133731640573952 + (2488738200707985824251328125 : Int) * 14044699356606124705999738634240000) * (1080361488969701900461518356480000 : Int) = (250002960165723496815548659359649 : Int) * 14044699356606124705999738634240000 * 2743105343087133731640573952 := rfl
  have hBridge77 : ((q11EdgeS004G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P02AtanValue.hi)) = N3.frac (250002960165723496815548659359649) (1080361488969701900461518356480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14044699356606124705999738634240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (254434430501 : Int) * 14044699356606124705999738634240000 ≤ (3250038464438151014276300532658387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13162459243011056024896999954317312 rfl
  have hInt80 : (3250038464438151014276300532658387 : Int) * 1099511627776 < ((254434430501 : Int)+1) * 14044699356606124705999738634240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 882240113595068681102738679922687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P02AtanValue.lo))) = N3.frac (254434430501) 1099511627776 := root129_rdn_cert (254434430501 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1080361488969701900461518356480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((254434431889 : Int)-1) * 1080361488969701900461518356480000 < (250002960165723496815548659359649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953247215754310842189946367770623 rfl
  have hInt84 : (250002960165723496815548659359649 : Int) * 1099511627776 ≤ (254434431889 : Int) * 1080361488969701900461518356480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127114273215391058271571988709376 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P02AtanValue.hi))) = N3.frac (254434431889) 1099511627776 := root129_rup_cert (254434431889 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P02.g.lo = N3.frac (254434430501) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (254434430501 : Int) * 1099511627776 = (254434430501 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P02AtanValue.lo))) = q11EdgeS004G031082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P02.g.hi = N3.frac (254434431889) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (254434431889 : Int) * 1099511627776 = (254434431889 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P02AtanValue.hi))) = q11EdgeS004G031082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P02.l.lo = N3.frac (1099143651839) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1099143651839 : Int) * 2199023255552 = (1099143651839 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.lo) = q11EdgeS004G031082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P02.l.hi = N3.frac (1099143653889) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1099143653889 : Int) * 2199023255552 = (1099143653889 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P02LogValue.hi) = q11EdgeS004G031082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P02.a.lo = N3.frac (528279034777) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (528279034777 : Int) * 549755813888 = (528279034777 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G031082P02AtanValue.lo = q11EdgeS004G031082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P02.a.hi = N3.frac (264139517389) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (264139517389 : Int) * 274877906944 = (264139517389 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G031082P02AtanValue.hi = q11EdgeS004G031082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P02_exact : edge (q11EdgeS004G031082X - pinnedEdge 2) q11EdgeS004G031082Y = q11EdgeS004G031082P02 := by
  rw [q11EdgeS004G031082P02U_exact]
  exact q11EdgeS004G031082P02AtU_exact

end Li2Lean.P0.Q11Data
end
