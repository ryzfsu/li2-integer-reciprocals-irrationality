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
def q11EdgeS004G031082E0U : Rat := ((11823704168072697970801 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082E0LogArgument : Rat := ((176162302897573877619757636992094583048581601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082E0AtanArgument : Rat := ((11823704168072697970801 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082E0U_exact : q11EdgeS004G031082X = q11EdgeS004G031082E0U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082E0U = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11823704168072697970801 : Int) * 6386789826413462245000 = (11823704168072697970801 : Int) * 6386789826413462245000 := rfl
  have hBridge6 : q11EdgeS004G031082X = q11EdgeS004G031082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G031082E0LogArgument_exact : q11EdgeS004G031082E0U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082E0LogArgument := by
  have hBridge1 : q11EdgeS004G031082E0U = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11823704168072697970801 : Int) * (11823704168072697970801 : Int) * (40791084286778503195773189768040440025000000 : Int) = (139799980254099690824735136992094583048581601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082E0U * q11EdgeS004G031082E0U) = N3.frac (139799980254099690824735136992094583048581601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0U ^ 2) = (q11EdgeS004G031082E0U * q11EdgeS004G031082E0U) := pow_two q11EdgeS004G031082E0U
  have hBridge8 : (q11EdgeS004G031082E0U ^ 2) = N3.frac (139799980254099690824735136992094583048581601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((139799980254099690824735136992094583048581601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (176162302897573877619757636992094583048581601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082E0U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (176162302897573877619757636992094583048581601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082E0LogArgument = N3.frac (176162302897573877619757636992094583048581601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176162302897573877619757636992094583048581601 : Int) * 40791084286778503195773189768040440025000000 = (176162302897573877619757636992094583048581601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082E0U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082E0AtanArgument_exact : q11EdgeS004G031082E0U / q11EdgeS004G031082Y = q11EdgeS004G031082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G031082E0U = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11823704168072697970801 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (11823704168072697970801 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082E0U / q11EdgeS004G031082Y) = N3.frac (11823704168072697970801) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082E0AtanArgument = N3.frac (11823704168072697970801) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11823704168072697970801 : Int) * 6030117962650000000000 = (11823704168072697970801 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082E0U / q11EdgeS004G031082Y) = q11EdgeS004G031082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082E0LogK : Int := 2
def q11EdgeS004G031082E0LogDown : Rat := ((1187100709617 : Rat) / 1099511627776)
def q11EdgeS004G031082E0LogUp : Rat := ((593550354809 : Rat) / 549755813888)
def q11EdgeS004G031082E0LogY : Rat := ((87589081841 : Rat) / 2286612337393)
theorem q11EdgeS004G031082E0LogK_exact : logRed q11EdgeS004G031082E0LogArgument = q11EdgeS004G031082E0LogK := by
  have hBridge1 : q11EdgeS004G031082E0LogArgument = N3.frac (176162302897573877619757636992094583048581601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7052546415114167960727464271136515863978401 : Int) * 176162302897573877619757636992094583048581601 + (-30457459994051544828877195556827391192537278 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082E0LogArgument.num = (176162302897573877619757636992094583048581601 : Int) ∧ q11EdgeS004G031082E0LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (7052546415114167960727464271136515863978401) (-30457459994051544828877195556827391192537278) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 176162302897573877619757636992094583048581601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (176162302897573877619757636992094583048581601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 176162302897573877619757636992094583048581601 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (176162302897573877619757636992094583048581601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (176162302897573877619757636992094583048581601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082E0LogArgument / pow2z (2 : Int)) = N3.frac (176162302897573877619757636992094583048581601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (176162302897573877619757636992094583048581601 : Int) * 3 ≤ (4 : Int) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124170439895734418273098125312363291254255197 rfl
  have hBridge42 : (q11EdgeS004G031082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (163164337147114012783092759072161760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163164337147114012783092759072161760099999999 rfl
  have hInt45 : (2 : Int) * 163164337147114012783092759072161760100000000 ≤ (176162302897573877619757636992094583048581601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202158234398493607293087392831960228945744803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G031082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 176162302897573877619757636992094583048581601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G031082E0LogDown_exact : rdn (q11EdgeS004G031082E0LogArgument / pow2z q11EdgeS004G031082E0LogK) = q11EdgeS004G031082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G031082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogArgument = N3.frac (176162302897573877619757636992094583048581601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163164337147114012783092759072161760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176162302897573877619757636992094583048581601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (176162302897573877619757636992094583048581601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E0LogArgument / pow2z q11EdgeS004G031082E0LogK) = N3.frac (176162302897573877619757636992094583048581601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163164337147114012783092759072161760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1187100709617 : Int) * 163164337147114012783092759072161760100000000 ≤ (176162302897573877619757636992094583048581601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153737684502112433287587526576255721774149376 rfl
  have hInt18 : (176162302897573877619757636992094583048581601 : Int) * 1099511627776 < ((1187100709617 : Int)+1) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9426652645001579495505232495906038325850623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082E0LogArgument / pow2z q11EdgeS004G031082E0LogK)) = N3.frac (1187100709617) 1099511627776 := root129_rdn_cert (1187100709617 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082E0LogDown = N3.frac (1187100709617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187100709617 : Int) * 1099511627776 = (1187100709617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082E0LogArgument / pow2z q11EdgeS004G031082E0LogK)) = q11EdgeS004G031082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082E0LogUp_exact : rup (q11EdgeS004G031082E0LogArgument / pow2z q11EdgeS004G031082E0LogK) = q11EdgeS004G031082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G031082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogArgument = N3.frac (176162302897573877619757636992094583048581601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163164337147114012783092759072161760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176162302897573877619757636992094583048581601 : Int) * 1 * (163164337147114012783092759072161760100000000 : Int) = (176162302897573877619757636992094583048581601 : Int) * 40791084286778503195773189768040440025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E0LogArgument / pow2z q11EdgeS004G031082E0LogK) = N3.frac (176162302897573877619757636992094583048581601) (163164337147114012783092759072161760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163164337147114012783092759072161760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1187100709618 : Int)-1) * 163164337147114012783092759072161760100000000 < (176162302897573877619757636992094583048581601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153737684502112433287587526576255721774149375 rfl
  have hInt18 : (176162302897573877619757636992094583048581601 : Int) * 1099511627776 ≤ (1187100709618 : Int) * 163164337147114012783092759072161760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9426652645001579495505232495906038325850624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082E0LogArgument / pow2z q11EdgeS004G031082E0LogK)) = N3.frac (1187100709618) 1099511627776 := root129_rup_cert (1187100709618 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082E0LogUp = N3.frac (593550354809) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187100709618 : Int) * 549755813888 = (593550354809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082E0LogArgument / pow2z q11EdgeS004G031082E0LogK)) = q11EdgeS004G031082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082E0LogY_exact : logCoordinate q11EdgeS004G031082E0LogDown = q11EdgeS004G031082E0LogY := by
  have hBridge1 : q11EdgeS004G031082E0LogDown = N3.frac (1187100709617) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1187100709617 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (87589081841 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082E0LogDown - (1 : Rat)) = N3.frac (87589081841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1187100709617 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2286612337393 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082E0LogDown + (1 : Rat)) = N3.frac (2286612337393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87589081841 : Int) * 1099511627776 * (2286612337393 : Int) = (87589081841 : Int) * 1099511627776 * (2286612337393 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082E0LogDown - (1 : Rat)) / (q11EdgeS004G031082E0LogDown + (1 : Rat))) = N3.frac (87589081841) (2286612337393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082E0LogDown = ((q11EdgeS004G031082E0LogDown - (1 : Rat)) / (q11EdgeS004G031082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082E0LogDown = N3.frac (87589081841) (2286612337393) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt23 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87589081841 : Int) * 2286612337393 = (87589081841 : Int) * 2286612337393 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082E0LogDown = q11EdgeS004G031082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082E0LogH0 : Rat := ((13546940068908496053229680402286629718159087609121404540432583955603126289269013660193411328320038779245904570864708471294515692 : Rat) / 13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785)
def q11EdgeS004G031082E0LogH1 : Rat := ((863982401894098835168619778793596600851429039873992499042665319180701050566726645619568754901062235747 : Rat) / 2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465)
def q11EdgeS004G031082E0LogH2 : Rat := ((99161694052359943411983971994323137620623531104760007147513280161257968673632 : Rat) / 495288783972698533321089034745526210634393069260046401455605351550772924031785)
def q11EdgeS004G031082E0LogH3 : Rat := ((2709575786072874943172257573857446501938184698123055 : Rat) / 18945383644995823375996639866585124448675472595013493)
def q11EdgeS004G031082E0LogH4 : Rat := ((57583602422016412089944468 : Rat) / 517631002170270007737608451)
def q11EdgeS004G031082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082E0LogP1 : Rat := ((7671847257749395949281 : Rat) / 5228595981517878866036449)
def q11EdgeS004G031082E0LogP2 : Rat := ((58857240346236926565358296233232771124416961 : Rat) / 27338215937944911076474227801710136289574996529601)
def q11EdgeS004G031082E0LogP3 : Rat := ((451543757948974872843882670878702834688959347068346631246252155041 : Rat) / 142940485995006791723258018685577549966635806424255815715903420360973426849)
def q11EdgeS004G031082E0LogP4 : Rat := ((3464174741174699887319347172206267844283548420198444400718051655291578162337442184475521 : Rat) / 747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201)
def q11EdgeS004G031082E0LogP5 : Rat := ((26576619488445844806967019385239328507886763148031134329001534538108606938179632135174090775180384380902050401 : Rat) / 3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249)
def q11EdgeS004G031082E0LogP6 : Rat := ((203891765342682408665601420640591222396413522350374149017122158131604610050856186736218029837074796259491407861724157604336701711681 : Rat) / 20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801)
theorem q11EdgeS004G031082E0LogH6_exact : hsum (q11EdgeS004G031082E0LogY ^ 2) 6 0 = q11EdgeS004G031082E0LogH6 := by
  have hBridge1 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt2 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge6 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge8 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082E0LogH5_exact : hsum (q11EdgeS004G031082E0LogY ^ 2) 5 1 = q11EdgeS004G031082E0LogH5 := by
  have hBridge1 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt2 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge6 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge8 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7671847257749395949281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5228595981517878866036449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH6)) = q11EdgeS004G031082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 5 0 q11EdgeS004G031082E0LogH6 q11EdgeS004G031082E0LogH5 q11EdgeS004G031082E0LogH6_exact hBridge32
theorem q11EdgeS004G031082E0LogH4_exact : hsum (q11EdgeS004G031082E0LogY ^ 2) 4 2 = q11EdgeS004G031082E0LogH4 := by
  have hBridge1 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt2 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge6 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge8 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogH4 = N3.frac (57583602422016412089944468) (517631002170270007737608451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57514555796696667526400939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7671847257749395949281 : Int) * (1 : Int) * (57514555796696667526400939 : Int) = (7671847257749395949281 : Int) * 5228595981517878866036449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH5) = N3.frac (7671847257749395949281) (57514555796696667526400939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57514555796696667526400939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (517631002170270007737608451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57514555796696667526400939 + (7671847257749395949281 : Int) * 9) * (517631002170270007737608451 : Int) = (57583602422016412089944468 : Int) * 9 * 57514555796696667526400939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH5)) = N3.frac (57583602422016412089944468) (517631002170270007737608451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (517631002170270007737608451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517631002170270007737608451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57583602422016412089944468 : Int) * 517631002170270007737608451 = (57583602422016412089944468 : Int) * 517631002170270007737608451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH5)) = q11EdgeS004G031082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 4 1 q11EdgeS004G031082E0LogH5 q11EdgeS004G031082E0LogH4 q11EdgeS004G031082E0LogH5_exact hBridge32
theorem q11EdgeS004G031082E0LogH3_exact : hsum (q11EdgeS004G031082E0LogY ^ 2) 3 3 = q11EdgeS004G031082E0LogH3 := by
  have hBridge1 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt2 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge6 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge8 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogH3 = N3.frac (2709575786072874943172257573857446501938184698123055) (18945383644995823375996639866585124448675472595013493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E0LogH4 = N3.frac (57583602422016412089944468) (517631002170270007737608451) := rfl
  have hInt19 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (517631002170270007737608451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2706483377856546196570948552369303492667924656430499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7671847257749395949281 : Int) * (57583602422016412089944468 : Int) * (2706483377856546196570948552369303492667924656430499 : Int) = (441772602332678085901288784020429895751434527508 : Int) * 5228595981517878866036449 * 517631002170270007737608451 := rfl
  have hBridge23 : ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH4) = N3.frac (441772602332678085901288784020429895751434527508) (2706483377856546196570948552369303492667924656430499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2706483377856546196570948552369303492667924656430499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18945383644995823375996639866585124448675472595013493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2706483377856546196570948552369303492667924656430499 + (441772602332678085901288784020429895751434527508 : Int) * 7) * (18945383644995823375996639866585124448675472595013493 : Int) = (2709575786072874943172257573857446501938184698123055 : Int) * 7 * 2706483377856546196570948552369303492667924656430499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH4)) = N3.frac (2709575786072874943172257573857446501938184698123055) (18945383644995823375996639866585124448675472595013493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18945383644995823375996639866585124448675472595013493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18945383644995823375996639866585124448675472595013493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2709575786072874943172257573857446501938184698123055 : Int) * 18945383644995823375996639866585124448675472595013493 = (2709575786072874943172257573857446501938184698123055 : Int) * 18945383644995823375996639866585124448675472595013493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH4)) = q11EdgeS004G031082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 3 2 q11EdgeS004G031082E0LogH4 q11EdgeS004G031082E0LogH3 q11EdgeS004G031082E0LogH4_exact hBridge32
theorem q11EdgeS004G031082E0LogH2_exact : hsum (q11EdgeS004G031082E0LogY ^ 2) 2 4 = q11EdgeS004G031082E0LogH2 := by
  have hBridge1 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt2 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge6 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge8 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogH2 = N3.frac (99161694052359943411983971994323137620623531104760007147513280161257968673632) (495288783972698533321089034745526210634393069260046401455605351550772924031785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E0LogH3 = N3.frac (2709575786072874943172257573857446501938184698123055) (18945383644995823375996639866585124448675472595013493) := rfl
  have hInt19 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18945383644995823375996639866585124448675472595013493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99057756794539706664217806949105242126878613852009280291121070310154584806357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7671847257749395949281 : Int) * (2709575786072874943172257573857446501938184698123055 : Int) * (99057756794539706664217806949105242126878613852009280291121070310154584806357 : Int) = (20787451564047349553233009043579098748983450550145371278441970220676773455 : Int) * 5228595981517878866036449 * 18945383644995823375996639866585124448675472595013493 := rfl
  have hBridge23 : ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH3) = N3.frac (20787451564047349553233009043579098748983450550145371278441970220676773455) (99057756794539706664217806949105242126878613852009280291121070310154584806357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99057756794539706664217806949105242126878613852009280291121070310154584806357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (495288783972698533321089034745526210634393069260046401455605351550772924031785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99057756794539706664217806949105242126878613852009280291121070310154584806357 + (20787451564047349553233009043579098748983450550145371278441970220676773455 : Int) * 5) * (495288783972698533321089034745526210634393069260046401455605351550772924031785 : Int) = (99161694052359943411983971994323137620623531104760007147513280161257968673632 : Int) * 5 * 99057756794539706664217806949105242126878613852009280291121070310154584806357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH3)) = N3.frac (99161694052359943411983971994323137620623531104760007147513280161257968673632) (495288783972698533321089034745526210634393069260046401455605351550772924031785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (495288783972698533321089034745526210634393069260046401455605351550772924031785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (495288783972698533321089034745526210634393069260046401455605351550772924031785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99161694052359943411983971994323137620623531104760007147513280161257968673632 : Int) * 495288783972698533321089034745526210634393069260046401455605351550772924031785 = (99161694052359943411983971994323137620623531104760007147513280161257968673632 : Int) * 495288783972698533321089034745526210634393069260046401455605351550772924031785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH3)) = q11EdgeS004G031082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 2 3 q11EdgeS004G031082E0LogH3 q11EdgeS004G031082E0LogH2 q11EdgeS004G031082E0LogH3_exact hBridge32
theorem q11EdgeS004G031082E0LogH1_exact : hsum (q11EdgeS004G031082E0LogY ^ 2) 1 5 = q11EdgeS004G031082E0LogH1 := by
  have hBridge1 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt2 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge6 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge8 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogH1 = N3.frac (863982401894098835168619778793596600851429039873992499042665319180701050566726645619568754901062235747) (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E0LogH2 = N3.frac (99161694052359943411983971994323137620623531104760007147513280161257968673632) (495288783972698533321089034745526210634393069260046401455605351550772924031785) := rfl
  have hInt19 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495288783972698533321089034745526210634393069260046401455605351550772924031785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7671847257749395949281 : Int) * (99161694052359943411983971994323137620623531104760007147513280161257968673632 : Int) * (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 : Int) = (760753370589382218088584827984135953690656850195976815213328008990214524223195607620726213114058592 : Int) * 5228595981517878866036449 * 495288783972698533321089034745526210634393069260046401455605351550772924031785 := rfl
  have hBridge23 : ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH2) = N3.frac (760753370589382218088584827984135953690656850195976815213328008990214524223195607620726213114058592) (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 + (760753370589382218088584827984135953690656850195976815213328008990214524223195607620726213114058592 : Int) * 3) * (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 : Int) = (863982401894098835168619778793596600851429039873992499042665319180701050566726645619568754901062235747 : Int) * 3 * 2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH2)) = N3.frac (863982401894098835168619778793596600851429039873992499042665319180701050566726645619568754901062235747) (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (863982401894098835168619778793596600851429039873992499042665319180701050566726645619568754901062235747 : Int) * 2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 = (863982401894098835168619778793596600851429039873992499042665319180701050566726645619568754901062235747 : Int) * 2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH2)) = q11EdgeS004G031082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 1 4 q11EdgeS004G031082E0LogH2 q11EdgeS004G031082E0LogH1 q11EdgeS004G031082E0LogH2_exact hBridge32
theorem q11EdgeS004G031082E0LogH0_exact : hsum (q11EdgeS004G031082E0LogY ^ 2) 0 6 = q11EdgeS004G031082E0LogH0 := by
  have hBridge1 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt2 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge6 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge8 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082E0LogH0 = N3.frac (13546940068908496053229680402286629718159087609121404540432583955603126289269013660193411328320038779245904570864708471294515692) (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082E0LogH1 = N3.frac (863982401894098835168619778793596600851429039873992499042665319180701050566726645619568754901062235747) (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465) := rfl
  have hInt19 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7671847257749395949281 : Int) * (863982401894098835168619778793596600851429039873992499042665319180701050566726645619568754901062235747 : Int) * (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 : Int) = (6628341020714978665304777431426825018238139301746664497600828064369042502715158432629825715437533227170838051371883277147907 : Int) * 5228595981517878866036449 * 2589664945570528358851593581896837394693215149071389566682355973515132508127510350035844086063844531465 := rfl
  have hBridge23 : ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH1) = N3.frac (6628341020714978665304777431426825018238139301746664497600828064369042502715158432629825715437533227170838051371883277147907) (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 + (6628341020714978665304777431426825018238139301746664497600828064369042502715158432629825715437533227170838051371883277147907 : Int) * 1) * (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 : Int) = (13546940068908496053229680402286629718159087609121404540432583955603126289269013660193411328320038779245904570864708471294515692 : Int) * 1 * 13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH1)) = N3.frac (13546940068908496053229680402286629718159087609121404540432583955603126289269013660193411328320038779245904570864708471294515692) (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13546940068908496053229680402286629718159087609121404540432583955603126289269013660193411328320038779245904570864708471294515692 : Int) * 13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 = (13546940068908496053229680402286629718159087609121404540432583955603126289269013660193411328320038779245904570864708471294515692 : Int) * 13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082E0LogY ^ 2) * q11EdgeS004G031082E0LogH1)) = q11EdgeS004G031082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 0 5 q11EdgeS004G031082E0LogH1 q11EdgeS004G031082E0LogH0 q11EdgeS004G031082E0LogH1_exact hBridge32
theorem q11EdgeS004G031082E0LogP0_exact : (q11EdgeS004G031082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082E0LogP0 := by
  have hBridge1 : q11EdgeS004G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082E0LogP1_exact : (q11EdgeS004G031082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082E0LogP1 := by
  have hBridge1 : q11EdgeS004G031082E0LogP1 = N3.frac (7671847257749395949281) (5228595981517878866036449) := rfl
  have hBridge2 : q11EdgeS004G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt4 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge8 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge10 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7671847257749395949281 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 1 * 5228595981517878866036449 := rfl
  have hBridge15 : (q11EdgeS004G031082E0LogP0 * (q11EdgeS004G031082E0LogY ^ 2)) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7671847257749395949281 : Int) * 5228595981517878866036449 = (7671847257749395949281 : Int) * 5228595981517878866036449 := rfl
  have hBridge19 : (q11EdgeS004G031082E0LogP0 * (q11EdgeS004G031082E0LogY ^ 2)) = q11EdgeS004G031082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 0 q11EdgeS004G031082E0LogP0 q11EdgeS004G031082E0LogP1 q11EdgeS004G031082E0LogP0_exact hBridge19
theorem q11EdgeS004G031082E0LogP2_exact : (q11EdgeS004G031082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082E0LogP2 := by
  have hBridge1 : q11EdgeS004G031082E0LogP2 = N3.frac (58857240346236926565358296233232771124416961) (27338215937944911076474227801710136289574996529601) := rfl
  have hBridge2 : q11EdgeS004G031082E0LogP1 = N3.frac (7671847257749395949281) (5228595981517878866036449) := rfl
  have hBridge3 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt4 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge8 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge10 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge9.trans hBridge8
  have hInt11 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27338215937944911076474227801710136289574996529601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7671847257749395949281 : Int) * (7671847257749395949281 : Int) * (27338215937944911076474227801710136289574996529601 : Int) = (58857240346236926565358296233232771124416961 : Int) * 5228595981517878866036449 * 5228595981517878866036449 := rfl
  have hBridge15 : (q11EdgeS004G031082E0LogP1 * (q11EdgeS004G031082E0LogY ^ 2)) = N3.frac (58857240346236926565358296233232771124416961) (27338215937944911076474227801710136289574996529601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27338215937944911076474227801710136289574996529601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27338215937944911076474227801710136289574996529601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58857240346236926565358296233232771124416961 : Int) * 27338215937944911076474227801710136289574996529601 = (58857240346236926565358296233232771124416961 : Int) * 27338215937944911076474227801710136289574996529601 := rfl
  have hBridge19 : (q11EdgeS004G031082E0LogP1 * (q11EdgeS004G031082E0LogY ^ 2)) = q11EdgeS004G031082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 1 q11EdgeS004G031082E0LogP1 q11EdgeS004G031082E0LogP2 q11EdgeS004G031082E0LogP1_exact hBridge19
theorem q11EdgeS004G031082E0LogP3_exact : (q11EdgeS004G031082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082E0LogP3 := by
  have hBridge1 : q11EdgeS004G031082E0LogP3 = N3.frac (451543757948974872843882670878702834688959347068346631246252155041) (142940485995006791723258018685577549966635806424255815715903420360973426849) := rfl
  have hBridge2 : q11EdgeS004G031082E0LogP2 = N3.frac (58857240346236926565358296233232771124416961) (27338215937944911076474227801710136289574996529601) := rfl
  have hBridge3 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt4 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge8 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge10 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge9.trans hBridge8
  have hInt11 : (27338215937944911076474227801710136289574996529601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142940485995006791723258018685577549966635806424255815715903420360973426849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58857240346236926565358296233232771124416961 : Int) * (7671847257749395949281 : Int) * (142940485995006791723258018685577549966635806424255815715903420360973426849 : Int) = (451543757948974872843882670878702834688959347068346631246252155041 : Int) * 27338215937944911076474227801710136289574996529601 * 5228595981517878866036449 := rfl
  have hBridge15 : (q11EdgeS004G031082E0LogP2 * (q11EdgeS004G031082E0LogY ^ 2)) = N3.frac (451543757948974872843882670878702834688959347068346631246252155041) (142940485995006791723258018685577549966635806424255815715903420360973426849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142940485995006791723258018685577549966635806424255815715903420360973426849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142940485995006791723258018685577549966635806424255815715903420360973426849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451543757948974872843882670878702834688959347068346631246252155041 : Int) * 142940485995006791723258018685577549966635806424255815715903420360973426849 = (451543757948974872843882670878702834688959347068346631246252155041 : Int) * 142940485995006791723258018685577549966635806424255815715903420360973426849 := rfl
  have hBridge19 : (q11EdgeS004G031082E0LogP2 * (q11EdgeS004G031082E0LogY ^ 2)) = q11EdgeS004G031082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 2 q11EdgeS004G031082E0LogP2 q11EdgeS004G031082E0LogP3 q11EdgeS004G031082E0LogP2_exact hBridge19
theorem q11EdgeS004G031082E0LogP4_exact : (q11EdgeS004G031082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082E0LogP4 := by
  have hBridge1 : q11EdgeS004G031082E0LogP4 = N3.frac (3464174741174699887319347172206267844283548420198444400718051655291578162337442184475521) (747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201) := rfl
  have hBridge2 : q11EdgeS004G031082E0LogP3 = N3.frac (451543757948974872843882670878702834688959347068346631246252155041) (142940485995006791723258018685577549966635806424255815715903420360973426849) := rfl
  have hBridge3 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt4 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge8 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge10 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge9.trans hBridge8
  have hInt11 : (142940485995006791723258018685577549966635806424255815715903420360973426849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (451543757948974872843882670878702834688959347068346631246252155041 : Int) * (7671847257749395949281 : Int) * (747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201 : Int) = (3464174741174699887319347172206267844283548420198444400718051655291578162337442184475521 : Int) * 142940485995006791723258018685577549966635806424255815715903420360973426849 * 5228595981517878866036449 := rfl
  have hBridge15 : (q11EdgeS004G031082E0LogP3 * (q11EdgeS004G031082E0LogY ^ 2)) = N3.frac (3464174741174699887319347172206267844283548420198444400718051655291578162337442184475521) (747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3464174741174699887319347172206267844283548420198444400718051655291578162337442184475521 : Int) * 747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201 = (3464174741174699887319347172206267844283548420198444400718051655291578162337442184475521 : Int) * 747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201 := rfl
  have hBridge19 : (q11EdgeS004G031082E0LogP3 * (q11EdgeS004G031082E0LogY ^ 2)) = q11EdgeS004G031082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 3 q11EdgeS004G031082E0LogP3 q11EdgeS004G031082E0LogP4 q11EdgeS004G031082E0LogP3_exact hBridge19
theorem q11EdgeS004G031082E0LogP5_exact : (q11EdgeS004G031082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082E0LogP5 := by
  have hBridge1 : q11EdgeS004G031082E0LogP5 = N3.frac (26576619488445844806967019385239328507886763148031134329001534538108606938179632135174090775180384380902050401) (3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249) := rfl
  have hBridge2 : q11EdgeS004G031082E0LogP4 = N3.frac (3464174741174699887319347172206267844283548420198444400718051655291578162337442184475521) (747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201) := rfl
  have hBridge3 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt4 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge8 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge10 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge9.trans hBridge8
  have hInt11 : (747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3464174741174699887319347172206267844283548420198444400718051655291578162337442184475521 : Int) * (7671847257749395949281 : Int) * (3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249 : Int) = (26576619488445844806967019385239328507886763148031134329001534538108606938179632135174090775180384380902050401 : Int) * 747378050669705154069723977459404731513193405215408244352772286728753970599570086590431193669219201 * 5228595981517878866036449 := rfl
  have hBridge15 : (q11EdgeS004G031082E0LogP4 * (q11EdgeS004G031082E0LogY ^ 2)) = N3.frac (26576619488445844806967019385239328507886763148031134329001534538108606938179632135174090775180384380902050401) (3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26576619488445844806967019385239328507886763148031134329001534538108606938179632135174090775180384380902050401 : Int) * 3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249 = (26576619488445844806967019385239328507886763148031134329001534538108606938179632135174090775180384380902050401 : Int) * 3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249 := rfl
  have hBridge19 : (q11EdgeS004G031082E0LogP4 * (q11EdgeS004G031082E0LogY ^ 2)) = q11EdgeS004G031082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 4 q11EdgeS004G031082E0LogP4 q11EdgeS004G031082E0LogP5 q11EdgeS004G031082E0LogP4_exact hBridge19
theorem q11EdgeS004G031082E0LogP6_exact : (q11EdgeS004G031082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082E0LogP6 := by
  have hBridge1 : q11EdgeS004G031082E0LogP6 = N3.frac (203891765342682408665601420640591222396413522350374149017122158131604610050856186736218029837074796259491407861724157604336701711681) (20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801) := rfl
  have hBridge2 : q11EdgeS004G031082E0LogP5 = N3.frac (26576619488445844806967019385239328507886763148031134329001534538108606938179632135174090775180384380902050401) (3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249) := rfl
  have hBridge3 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hInt4 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge8 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge10 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge9.trans hBridge8
  have hInt11 : (3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26576619488445844806967019385239328507886763148031134329001534538108606938179632135174090775180384380902050401 : Int) * (7671847257749395949281 : Int) * (20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801 : Int) = (203891765342682408665601420640591222396413522350374149017122158131604610050856186736218029837074796259491407861724157604336701711681 : Int) * 3907737872406286024405303210636422191382640539630492893487729618337303678720432468040629582281270200871207426497355436657249 * 5228595981517878866036449 := rfl
  have hBridge15 : (q11EdgeS004G031082E0LogP5 * (q11EdgeS004G031082E0LogY ^ 2)) = N3.frac (203891765342682408665601420640591222396413522350374149017122158131604610050856186736218029837074796259491407861724157604336701711681) (20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203891765342682408665601420640591222396413522350374149017122158131604610050856186736218029837074796259491407861724157604336701711681 : Int) * 20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801 = (203891765342682408665601420640591222396413522350374149017122158131604610050856186736218029837074796259491407861724157604336701711681 : Int) * 20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801 := rfl
  have hBridge19 : (q11EdgeS004G031082E0LogP5 * (q11EdgeS004G031082E0LogY ^ 2)) = q11EdgeS004G031082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0LogY ^ 2) 5 q11EdgeS004G031082E0LogP5 q11EdgeS004G031082E0LogP6 q11EdgeS004G031082E0LogP5_exact hBridge19
def q11EdgeS004G031082E0LogPositive : QI := ⟨((804260985605 : Rat) / 549755813888), ((402130492803 : Rat) / 274877906944)⟩
theorem q11EdgeS004G031082E0LogPositive_exact : logPos q11EdgeS004G031082E0LogArgument q11EdgeS004G031082E0LogK = q11EdgeS004G031082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082E0LogArgument q11EdgeS004G031082E0LogK q11EdgeS004G031082E0LogDown q11EdgeS004G031082E0LogUp q11EdgeS004G031082E0LogY q11EdgeS004G031082E0LogH0 q11EdgeS004G031082E0LogP6 q11EdgeS004G031082E0LogPositive
    q11EdgeS004G031082E0LogDown_exact q11EdgeS004G031082E0LogUp_exact q11EdgeS004G031082E0LogY_exact q11EdgeS004G031082E0LogH0_exact q11EdgeS004G031082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E0LogDown = N3.frac (1187100709617) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082E0LogUp = N3.frac (593550354809) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082E0LogY = N3.frac (87589081841) (2286612337393) := rfl
  have hBridge7 : q11EdgeS004G031082E0LogH0 = N3.frac (13546940068908496053229680402286629718159087609121404540432583955603126289269013660193411328320038779245904570864708471294515692) (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785) := rfl
  have hBridge8 : q11EdgeS004G031082E0LogP6 = N3.frac (203891765342682408665601420640591222396413522350374149017122158131604610050856186736218029837074796259491407861724157604336701711681) (20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1187100709617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187100709616 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2286612337393 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2286612337392 rfl
  have hInt15 : (0 : Int) * 2286612337393 ≤ (87589081841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87589081841 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G031082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87589081841 : Int) * (13546940068908496053229680402286629718159087609121404540432583955603126289269013660193411328320038779245904570864708471294515692 : Int) * (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 : Int) = (1186564042390748440346559969126157413923899088453223720396818589630425739066242277548027668725200397675663267721544934430821334161046748972 : Int) * 2286612337393 * 13540311727887781074564375624855202893140849469819657875934983127538757246766298501760781502604601246018733732813336588017367785 := rfl
  have hBridge21 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0) = N3.frac (1186564042390748440346559969126157413923899088453223720396818589630425739066242277548027668725200397675663267721544934430821334161046748972) (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1186564042390748440346559969126157413923899088453223720396818589630425739066242277548027668725200397675663267721544934430821334161046748972 : Int) * (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 : Int) = (2373128084781496880693119938252314827847798176906447440793637179260851478132484555096055337450400795351326535443089868861642668322093497944 : Int) * 1 * 30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) = N3.frac (2373128084781496880693119938252314827847798176906447440793637179260851478132484555096055337450400795351326535443089868861642668322093497944) (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46720023345333458137576695191969271372305733694284805187535204005835176985335075496994698924665576964548120759343858224005347472226117397708947348244882546975793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87589081841 : Int) * (203891765342682408665601420640591222396413522350374149017122158131604610050856186736218029837074796259491407861724157604336701711681 : Int) * (46720023345333458137576695191969271372305733694284805187535204005835176985335075496994698924665576964548120759343858224005347472226117397708947348244882546975793 : Int) = (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721 : Int) * 2286612337393 * 20431982536488732764471489517521996992496585518174630175142177738982565952068038316471289057989701716875748661112768674871375620939662051110354068801 := rfl
  have hBridge31 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) = N3.frac (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721) (46720023345333458137576695191969271372305733694284805187535204005835176985335075496994698924665576964548120759343858224005347472226117397708947348244882546975793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2286612337393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (87589081841 : Int) * (87589081841 : Int) * (5228595981517878866036449 : Int) = (7671847257749395949281 : Int) * 2286612337393 * 2286612337393 := rfl
  have hBridge36 : (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) = N3.frac (7671847257749395949281) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G031082E0LogY ^ 2) = (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogY) := pow_two q11EdgeS004G031082E0LogY
  have hBridge38 : (q11EdgeS004G031082E0LogY ^ 2) = N3.frac (7671847257749395949281) (5228595981517878866036449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5228595981517878866036449 - (7671847257749395949281 : Int) * 1) * (5228595981517878866036449 : Int) = (5220924134260129470087168 : Int) * 1 * 5228595981517878866036449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2)) = N3.frac (5220924134260129470087168) (5228595981517878866036449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46720023345333458137576695191969271372305733694284805187535204005835176985335075496994698924665576964548120759343858224005347472226117397708947348244882546975793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5228595981517878866036449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46651471695091048099677090232772485373168113490345802287916601326801288440682426296564071125499273785129781867455070006740028009134745358086108056724315073150976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5220924134260129470087168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721 : Int) * 5228595981517878866036449 * (46651471695091048099677090232772485373168113490345802287916601326801288440682426296564071125499273785129781867455070006740028009134745358086108056724315073150976 : Int) = (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721 : Int) * 46720023345333458137576695191969271372305733694284805187535204005835176985335075496994698924665576964548120759343858224005347472226117397708947348244882546975793 * (5220924134260129470087168 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))) = N3.frac (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721) (46651471695091048099677090232772485373168113490345802287916601326801288440682426296564071125499273785129781867455070006740028009134745358086108056724315073150976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (46651471695091048099677090232772485373168113490345802287916601326801288440682426296564071125499273785129781867455070006740028009134745358086108056724315073150976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721 : Int) * (23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488 : Int) = (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721 : Int) * 1 * 46651471695091048099677090232772485373168113490345802287916601326801288440682426296564071125499273785129781867455070006740028009134745358086108056724315073150976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2)))) = N3.frac (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721) (23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G031082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G031082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G031082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G031082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((593550354809 : Int) * 1099511627776 - (1187100709617 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G031082E0LogUp - q11EdgeS004G031082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1187100709617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1187100709617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1187100709617 : Int) = (1 : Int) * 1099511627776 * (1187100709617 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G031082E0LogUp - q11EdgeS004G031082E0LogDown) / q11EdgeS004G031082E0LogDown) = N3.frac (1) (1187100709617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2373128084781496880693119938252314827847798176906447440793637179260851478132484555096055337450400795351326535443089868861642668322093497944 : Int) * 23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488 - (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721 : Int) * 30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505) * (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) = (2064986948587705934739812673166980394999343822391130645533173233213923727891680992102769169691160667145919883117785494729565217699388583060359278450001004257277677 : Int) * 30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 * 23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) = N3.frac (2064986948587705934739812673166980394999343822391130645533173233213923727891680992102769169691160667145919883117785494729565217699388583060359278450001004257277677) (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G031082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2064986948587705934739812673166980394999343822391130645533173233213923727891680992102769169691160667145919883117785494729565217699388583060359278450001004257277677 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640) * (2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 : Int) = (3758759986357493273951033200348777618974284406508957628196293682369727104272671169305540553957353329878204927396846225072462536400273750773872068201737357150224296027368858673501 : Int) * 26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) + ((q11EdgeS004G031082E0LogK : Rat) * L2.lo)) = N3.frac (3758759986357493273951033200348777618974284406508957628196293682369727104272671169305540553957353329878204927396846225072462536400273750773872068201737357150224296027368858673501) (2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2373128084781496880693119938252314827847798176906447440793637179260851478132484555096055337450400795351326535443089868861642668322093497944 : Int) * 23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488 + (17858692521306176903082370433974611225105696154026004015231442418883659838397333712159779694219324225610993596236868051773029862744431894684721 : Int) * 30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505) * (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) = (2064986948587705975993392397384249041119619524872482575527331349013993003076312979724023396389001542235010976764424455890960425006553782656058261389638680978983187 : Int) * 30961443849135329665713916166799790394662053813353892705871273374559415135226703107929974517809065972635616976254399517289640826538189084505 * 23325735847545524049838545116386242686584056745172901143958300663400644220341213148282035562749636892564890933727535003370014004567372679043054028362157536575488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) = N3.frac (2064986948587705975993392397384249041119619524872482575527331349013993003076312979724023396389001542235010976764424455890960425006553782656058261389638680978983187) (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1187100709617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2064986948587705975993392397384249041119619524872482575527331349013993003076312979724023396389001542235010976764424455890960425006553782656058261389638680978983187 : Int) * 1187100709617 + (1 : Int) * 26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640) * (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) = (2064986948610400954343297736911488701054081951449502898360491380117312054396566120445463158717656185232276607983586295820610780975044823749957854949192926158457107 : Int) * 26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 * 1187100709617 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) + ((q11EdgeS004G031082E0LogUp - q11EdgeS004G031082E0LogDown) / q11EdgeS004G031082E0LogDown)) = N3.frac (2064986948610400954343297736911488701054081951449502898360491380117312054396566120445463158717656185232276607983586295820610780975044823749957854949192926158457107) (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G031082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2064986948610400954343297736911488701054081951449502898360491380117312054396566120445463158717656185232276607983586295820610780975044823749957854949192926158457107 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640) * (2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 : Int) = (3758759986359657639686789837307122885946813357035884095465554786761276951698840450585595550178464982296235497142458604367131731702528126856042870208434301653032760535951601737379 : Int) * 26941224903915080277563519609426110303004585540674700821271837266227744074494101186265751074975830610912449028455302928892366175275315444294727402758291954744688640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) + ((q11EdgeS004G031082E0LogUp - q11EdgeS004G031082E0LogDown) / q11EdgeS004G031082E0LogDown)) + ((q11EdgeS004G031082E0LogK : Rat) * L2.hi)) = N3.frac (3758759986359657639686789837307122885946813357035884095465554786761276951698840450585595550178464982296235497142458604367131731702528126856042870208434301653032760535951601737379) (2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1608521971210 : Int) * 2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 ≤ (3758759986357493273951033200348777618974284406508957628196293682369727104272671169305540553957353329878204927396846225072462536400273750773872068201737357150224296027368858673501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1478176930588358043301069825597883884016220269528594220503203136369138165808772786928465289857633702034509954813165526389840651110280031778714176035646531116024046472380626763776 rfl
  have hInt114 : (3758759986357493273951033200348777618974284406508957628196293682369727104272671169305540553957353329878204927396846225072462536400273750773872068201737357150224296027368858673501 : Int) * 1099511627776 < ((1608521971210 : Int)+1) * 2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091138493750467208999528281685337389692560547567610615509812349988335596178350815582535445899796432825762360064850271119578425358694600894046539712023828947975953527619373236223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) + ((q11EdgeS004G031082E0LogK : Rat) * L2.lo))) = N3.frac (1608521971210) 1099511627776 := root129_rdn_cert (1608521971210 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1608521971212 : Int)-1) * 2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 < (3758759986359657639686789837307122885946813357035884095465554786761276951698840450585595550178464982296235497142458604367131731702528126856042870208434301653032760535951601737379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288606799473912580066157714705260479453332397914851962806622453003494844182923002293466320490121720301203032153195415106182943168205445148718163696445986434959795420053953839103 rfl
  have hInt118 : (3758759986359657639686789837307122885946813357035884095465554786761276951698840450585595550178464982296235497142458604367131731702528126856042870208434301653032760535951601737379 : Int) * 1099511627776 ≤ (1608521971212 : Int) * 2569315424338825252300598107283221273708780817096204836013015486357473761987123602511000735757430134860272314878015797509419076468974632672760715747670360064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1280708624864912672234440392577960794255448419181352873206393033353978917804200600217534415267308414559069282724820382403236133300769187524042552051224373629040204579946046160896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) + ((q11EdgeS004G031082E0LogUp - q11EdgeS004G031082E0LogDown) / q11EdgeS004G031082E0LogDown)) + ((q11EdgeS004G031082E0LogK : Rat) * L2.hi))) = N3.frac (1608521971212) 1099511627776 := root129_rup_cert (1608521971212 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G031082E0LogPositive.lo = N3.frac (804260985605) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G031082E0LogPositive.hi = N3.frac (402130492803) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1608521971210 : Int) * 549755813888 = (804260985605 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) + ((q11EdgeS004G031082E0LogK : Rat) * L2.lo))) = q11EdgeS004G031082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1608521971212 : Int) * 274877906944 = (402130492803 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082E0LogY * q11EdgeS004G031082E0LogP6) / ((1 : Rat) - (q11EdgeS004G031082E0LogY ^ 2))))) + ((q11EdgeS004G031082E0LogUp - q11EdgeS004G031082E0LogDown) / q11EdgeS004G031082E0LogDown)) + ((q11EdgeS004G031082E0LogK : Rat) * L2.hi))) = q11EdgeS004G031082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G031082E0LogValue : QI := ⟨((804260985605 : Rat) / 549755813888), ((402130492803 : Rat) / 274877906944)⟩
theorem q11EdgeS004G031082E0LogValue_exact : logI q11EdgeS004G031082E0LogArgument = q11EdgeS004G031082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082E0LogArgument q11EdgeS004G031082E0LogK q11EdgeS004G031082E0LogPositive q11EdgeS004G031082E0LogValue q11EdgeS004G031082E0LogK_exact q11EdgeS004G031082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E0LogArgument = N3.frac (176162302897573877619757636992094583048581601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (176162302897573877619757636992094583048581601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176162302897573877619757636992094583048581600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082E0LogPositive.lo = N3.frac (804260985605) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G031082E0LogPositive.hi = N3.frac (402130492803) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G031082E0LogValue.lo = N3.frac (804260985605) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G031082E0LogValue.hi = N3.frac (402130492803) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (804260985605 : Int) * 549755813888 = (804260985605 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G031082E0LogPositive.lo = q11EdgeS004G031082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402130492803 : Int) * 274877906944 = (402130492803 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G031082E0LogPositive.hi = q11EdgeS004G031082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082E0AtanMagnitude : Rat := ((11823704168072697970801 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082E0AtanReduced : Rat := ((6030117962650000000000 : Rat) / 11823704168072697970801)
def q11EdgeS004G031082E0AtanRatio : Rat := ((236531757227302029199 : Rat) / 29677526298795395941602)
def q11EdgeS004G031082E0AtanDown : Rat := ((8763177051 : Rat) / 1099511627776)
def q11EdgeS004G031082E0AtanUp : Rat := ((2190794263 : Rat) / 274877906944)
def q11EdgeS004G031082E0AtanIndex : Nat := 2
theorem q11EdgeS004G031082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082E0AtanArgument = q11EdgeS004G031082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082E0AtanArgument = N3.frac (11823704168072697970801) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (11823704168072697970801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11823704168072697970801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082E0AtanMagnitude = N3.frac (11823704168072697970801) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11823704168072697970801 : Int) * 6030117962650000000000 = (11823704168072697970801 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082E0AtanArgument = q11EdgeS004G031082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082E0AtanMagnitude = q11EdgeS004G031082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G031082E0AtanMagnitude = N3.frac (11823704168072697970801) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (11823704168072697970801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5793586205422697970800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (11823704168072697970801 : Int) = (6030117962650000000000 : Int) * 1 * (11823704168072697970801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082E0AtanMagnitude) = N3.frac (6030117962650000000000) (11823704168072697970801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082E0AtanReduced = N3.frac (6030117962650000000000) (11823704168072697970801) := rfl
  have hInt14 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 11823704168072697970801 = (6030117962650000000000 : Int) * 11823704168072697970801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082E0AtanMagnitude) = q11EdgeS004G031082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082E0AtanIndex_exact : atIdx q11EdgeS004G031082E0AtanReduced = q11EdgeS004G031082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G031082E0AtanReduced = N3.frac (6030117962650000000000) (11823704168072697970801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11823704168072697970801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11823704168072697970800 rfl
  have hInt12 : (1 : Int) * 11823704168072697970801 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36417239533127302029199 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11823704168072697970801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11823704168072697970800 rfl
  have hInt24 : (3 : Int) * 11823704168072697970801 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12769831196981906087597 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11823704168072697970801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11823704168072697970800 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (6030117962650000000000 : Int) * 8 < (5 : Int) * 11823704168072697970801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10877577139163489854004 rfl
  have hBridge37 : q11EdgeS004G031082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G031082E0AtanIndex]
theorem q11EdgeS004G031082E0AtanRatio_exact : (q11EdgeS004G031082E0AtanReduced - (q11EdgeS004G031082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082E0AtanReduced * ((q11EdgeS004G031082E0AtanIndex : Rat) / 4)) = q11EdgeS004G031082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G031082E0AtanReduced = N3.frac (6030117962650000000000) (11823704168072697970801) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G031082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G031082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23647408336145395941602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 2 - (1 : Int) * 11823704168072697970801) * (23647408336145395941602 : Int) = (236531757227302029199 : Int) * 11823704168072697970801 * 2 := rfl
  have hBridge16 : (q11EdgeS004G031082E0AtanReduced - ((q11EdgeS004G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (236531757227302029199) (23647408336145395941602) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (1 : Int) * (11823704168072697970801 : Int) = (3015058981325000000000 : Int) * 11823704168072697970801 * 2 := rfl
  have hBridge22 : (q11EdgeS004G031082E0AtanReduced * ((q11EdgeS004G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3015058981325000000000) (11823704168072697970801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11823704168072697970801 + (3015058981325000000000 : Int) * 1) * (11823704168072697970801 : Int) = (14838763149397697970801 : Int) * 1 * 11823704168072697970801 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082E0AtanReduced * ((q11EdgeS004G031082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14838763149397697970801) (11823704168072697970801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23647408336145395941602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11823704168072697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29677526298795395941602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14838763149397697970801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (236531757227302029199 : Int) * 11823704168072697970801 * (29677526298795395941602 : Int) = (236531757227302029199 : Int) * 23647408336145395941602 * (14838763149397697970801 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082E0AtanReduced - ((q11EdgeS004G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082E0AtanReduced * ((q11EdgeS004G031082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (236531757227302029199) (29677526298795395941602) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082E0AtanRatio = N3.frac (236531757227302029199) (29677526298795395941602) := rfl
  have hInt35 : (29677526298795395941602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29677526298795395941602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (236531757227302029199 : Int) * 29677526298795395941602 = (236531757227302029199 : Int) * 29677526298795395941602 := rfl
  have hBridge38 : ((q11EdgeS004G031082E0AtanReduced - ((q11EdgeS004G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082E0AtanReduced * ((q11EdgeS004G031082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082E0AtanDown_exact : rdn q11EdgeS004G031082E0AtanRatio = q11EdgeS004G031082E0AtanDown := by
  have hBridge1 : q11EdgeS004G031082E0AtanRatio = N3.frac (236531757227302029199) (29677526298795395941602) := rfl
  have hInt2 : 0 < (29677526298795395941602 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8763177051 : Int) * 29677526298795395941602 ≤ (236531757227302029199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17655723893475188855722 rfl
  have hInt4 : (236531757227302029199 : Int) * 1099511627776 < ((8763177051 : Int)+1) * 29677526298795395941602 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12021802405320207085879 rfl
  have hBridge5 : (rdn q11EdgeS004G031082E0AtanRatio) = N3.frac (8763177051) 1099511627776 := root129_rdn_cert (8763177051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8763177051 : Int) * 1099511627776 = (8763177051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082E0AtanRatio) = q11EdgeS004G031082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082E0AtanUp_exact : rup q11EdgeS004G031082E0AtanRatio = q11EdgeS004G031082E0AtanUp := by
  have hBridge1 : q11EdgeS004G031082E0AtanRatio = N3.frac (236531757227302029199) (29677526298795395941602) := rfl
  have hInt2 : 0 < (29677526298795395941602 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8763177052 : Int)-1) * 29677526298795395941602 < (236531757227302029199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17655723893475188855721 rfl
  have hInt4 : (236531757227302029199 : Int) * 1099511627776 ≤ (8763177052 : Int) * 29677526298795395941602 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12021802405320207085880 rfl
  have hBridge5 : (rup q11EdgeS004G031082E0AtanRatio) = N3.frac (8763177052) 1099511627776 := root129_rup_cert (8763177052 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082E0AtanUp = N3.frac (2190794263) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8763177052 : Int) * 274877906944 = (2190794263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082E0AtanRatio) = q11EdgeS004G031082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082E0AtanH0 : Rat := ((994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G031082E0AtanH1 : Rat := ((822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G031082E0AtanH2 : Rat := ((136041051450790523693097813701726790344815335341319998594764512395369484677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G031082E0AtanH3 : Rat := ((16075723776649475375054124781709696443889371838615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G031082E0AtanH4 : Rat := ((13297492876312676364258527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082E0AtanP1 : Rat := ((76793272027173056601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082E0AtanP2 : Rat := ((5897206628639399854002351949041149673201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082E0AtanP3 : Rat := ((452865792833553552412973701713924191945253331420003425849801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082E0AtanP4 : Rat := ((34777046020868476498338636656246601182829000966194026390175164133102549097586401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082E0AtanP5 : Rat := ((2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082E0AtanP6 : Rat := ((205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082E0AtanH6_exact : hsum (-q11EdgeS004G031082E0AtanDown ^ 2) 6 0 = q11EdgeS004G031082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge8 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (-76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082E0AtanH5_exact : hsum (-q11EdgeS004G031082E0AtanDown ^ 2) 5 1 = q11EdgeS004G031082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge8 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (-76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-76793272027173056601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH6)) = q11EdgeS004G031082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E0AtanDown ^ 2) 5 0 q11EdgeS004G031082E0AtanH6 q11EdgeS004G031082E0AtanH5 q11EdgeS004G031082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_92c7ac28bf6a63c5 : q11EdgeS004G031082E0AtanH4 = N3.frac (13297492876312676364258527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanH4_exact : hsum (-q11EdgeS004G031082E0AtanDown ^ 2) 4 2 = q11EdgeS004G031082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge8 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (-76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E0AtanH4 = N3.frac (13297492876312676364258527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92c7ac28bf6a63c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-76793272027173056601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-76793272027173056601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH5) = N3.frac (-76793272027173056601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-76793272027173056601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297492876312676364258527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH5)) = N3.frac (13297492876312676364258527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297492876312676364258527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297492876312676364258527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH5)) = q11EdgeS004G031082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E0AtanDown ^ 2) 4 1 q11EdgeS004G031082E0AtanH5 q11EdgeS004G031082E0AtanH4 q11EdgeS004G031082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_71f0bcfad1400e6c : q11EdgeS004G031082E0AtanH3 = N3.frac (16075723776649475375054124781709696443889371838615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanH3_exact : hsum (-q11EdgeS004G031082E0AtanDown ^ 2) 3 3 = q11EdgeS004G031082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge8 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (-76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E0AtanH3 = N3.frac (16075723776649475375054124781709696443889371838615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71f0bcfad1400e6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E0AtanH4 = N3.frac (13297492876312676364258527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92c7ac28bf6a63c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-76793272027173056601 : Int) * (13297492876312676364258527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-113461998636675026629768309916681760840876303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH4) = N3.frac (-113461998636675026629768309916681760840876303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-113461998636675026629768309916681760840876303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075723776649475375054124781709696443889371838615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH4)) = N3.frac (16075723776649475375054124781709696443889371838615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075723776649475375054124781709696443889371838615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075723776649475375054124781709696443889371838615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH4)) = q11EdgeS004G031082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E0AtanDown ^ 2) 3 2 q11EdgeS004G031082E0AtanH4 q11EdgeS004G031082E0AtanH3 q11EdgeS004G031082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1728381b66875aef : q11EdgeS004G031082E0AtanH2 = N3.frac (136041051450790523693097813701726790344815335341319998594764512395369484677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanH2_exact : hsum (-q11EdgeS004G031082E0AtanDown ^ 2) 2 4 = q11EdgeS004G031082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge8 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (-76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E0AtanH2 = N3.frac (136041051450790523693097813701726790344815335341319998594764512395369484677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1728381b66875aef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E0AtanH3 = N3.frac (16075723776649475375054124781709696443889371838615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71f0bcfad1400e6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-76793272027173056601 : Int) * (16075723776649475375054124781709696443889371838615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1234507429013936963218771095587074780184943620532236119833020832447615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH3) = N3.frac (-1234507429013936963218771095587074780184943620532236119833020832447615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1234507429013936963218771095587074780184943620532236119833020832447615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136041051450790523693097813701726790344815335341319998594764512395369484677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH3)) = N3.frac (136041051450790523693097813701726790344815335341319998594764512395369484677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136041051450790523693097813701726790344815335341319998594764512395369484677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136041051450790523693097813701726790344815335341319998594764512395369484677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH3)) = q11EdgeS004G031082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E0AtanDown ^ 2) 2 3 q11EdgeS004G031082E0AtanH3 q11EdgeS004G031082E0AtanH2 q11EdgeS004G031082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e17778b3b5b3ed53 : q11EdgeS004G031082E0AtanH1 = N3.frac (822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanH1_exact : hsum (-q11EdgeS004G031082E0AtanDown ^ 2) 1 5 = q11EdgeS004G031082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge8 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (-76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E0AtanH1 = N3.frac (822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e17778b3b5b3ed53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E0AtanH2 = N3.frac (136041051450790523693097813701726790344815335341319998594764512395369484677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1728381b66875aef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-76793272027173056601 : Int) * (136041051450790523693097813701726790344815335341319998594764512395369484677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-10447037470923202492118388996709010725382753242114926905249852952193756934886234241436323202877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH2) = N3.frac (-10447037470923202492118388996709010725382753242114926905249852952193756934886234241436323202877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-10447037470923202492118388996709010725382753242114926905249852952193756934886234241436323202877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH2)) = N3.frac (822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH2)) = q11EdgeS004G031082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E0AtanDown ^ 2) 1 4 q11EdgeS004G031082E0AtanH2 q11EdgeS004G031082E0AtanH1 q11EdgeS004G031082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_912aab5c4432d820 : q11EdgeS004G031082E0AtanH0 = N3.frac (994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanH0_exact : hsum (-q11EdgeS004G031082E0AtanDown ^ 2) 0 6 = q11EdgeS004G031082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge8 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (-76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082E0AtanH0 = N3.frac (994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_912aab5c4432d820
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082E0AtanH1 = N3.frac (822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e17778b3b5b3ed53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-76793272027173056601 : Int) * (822323667717137612114607001708287437089865092847584971648895269452698013154741953056116094500973129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-21049641703128271758589069148995060388971698912389992720782483209122247038003662098154533390178020441696698561299024843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH1) = N3.frac (-21049641703128271758589069148995060388971698912389992720782483209122247038003662098154533390178020441696698561299024843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-21049641703128271758589069148995060388971698912389992720782483209122247038003662098154533390178020441696698561299024843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH1)) = N3.frac (994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082E0AtanDown ^ 2)) * q11EdgeS004G031082E0AtanH1)) = q11EdgeS004G031082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082E0AtanDown ^ 2) 0 5 q11EdgeS004G031082E0AtanH1 q11EdgeS004G031082E0AtanH0 q11EdgeS004G031082E0AtanH1_exact hBridge33
theorem q11EdgeS004G031082E0AtanP0_exact : (q11EdgeS004G031082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b6dd8e072c153c7 : q11EdgeS004G031082E0AtanP1 = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanP1_exact : (q11EdgeS004G031082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G031082E0AtanP1 = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b6dd8e072c153c7
  have hBridge2 : q11EdgeS004G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge10 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (76793272027173056601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E0AtanP0 * (q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76793272027173056601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (76793272027173056601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E0AtanP0 * (q11EdgeS004G031082E0AtanDown ^ 2)) = q11EdgeS004G031082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0AtanDown ^ 2) 0 q11EdgeS004G031082E0AtanP0 q11EdgeS004G031082E0AtanP1 q11EdgeS004G031082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c26511aa44d72375 : q11EdgeS004G031082E0AtanP2 = N3.frac (5897206628639399854002351949041149673201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanP2_exact : (q11EdgeS004G031082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G031082E0AtanP2 = N3.frac (5897206628639399854002351949041149673201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c26511aa44d72375
  have hBridge2 : q11EdgeS004G031082E0AtanP1 = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b6dd8e072c153c7
  have hBridge3 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge10 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76793272027173056601 : Int) * (76793272027173056601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5897206628639399854002351949041149673201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E0AtanP1 * (q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (5897206628639399854002351949041149673201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5897206628639399854002351949041149673201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5897206628639399854002351949041149673201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E0AtanP1 * (q11EdgeS004G031082E0AtanDown ^ 2)) = q11EdgeS004G031082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0AtanDown ^ 2) 1 q11EdgeS004G031082E0AtanP1 q11EdgeS004G031082E0AtanP2 q11EdgeS004G031082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_08ed388f73232b1d : q11EdgeS004G031082E0AtanP3 = N3.frac (452865792833553552412973701713924191945253331420003425849801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanP3_exact : (q11EdgeS004G031082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G031082E0AtanP3 = N3.frac (452865792833553552412973701713924191945253331420003425849801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08ed388f73232b1d
  have hBridge2 : q11EdgeS004G031082E0AtanP2 = N3.frac (5897206628639399854002351949041149673201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c26511aa44d72375
  have hBridge3 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge10 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5897206628639399854002351949041149673201 : Int) * (76793272027173056601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (452865792833553552412973701713924191945253331420003425849801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E0AtanP2 * (q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (452865792833553552412973701713924191945253331420003425849801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452865792833553552412973701713924191945253331420003425849801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (452865792833553552412973701713924191945253331420003425849801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E0AtanP2 * (q11EdgeS004G031082E0AtanDown ^ 2)) = q11EdgeS004G031082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0AtanDown ^ 2) 2 q11EdgeS004G031082E0AtanP2 q11EdgeS004G031082E0AtanP3 q11EdgeS004G031082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c0c0d3b8a52edc9 : q11EdgeS004G031082E0AtanP4 = N3.frac (34777046020868476498338636656246601182829000966194026390175164133102549097586401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanP4_exact : (q11EdgeS004G031082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G031082E0AtanP4 = N3.frac (34777046020868476498338636656246601182829000966194026390175164133102549097586401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c0c0d3b8a52edc9
  have hBridge2 : q11EdgeS004G031082E0AtanP3 = N3.frac (452865792833553552412973701713924191945253331420003425849801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08ed388f73232b1d
  have hBridge3 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge10 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452865792833553552412973701713924191945253331420003425849801 : Int) * (76793272027173056601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34777046020868476498338636656246601182829000966194026390175164133102549097586401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E0AtanP3 * (q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (34777046020868476498338636656246601182829000966194026390175164133102549097586401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34777046020868476498338636656246601182829000966194026390175164133102549097586401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34777046020868476498338636656246601182829000966194026390175164133102549097586401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E0AtanP3 * (q11EdgeS004G031082E0AtanDown ^ 2)) = q11EdgeS004G031082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0AtanDown ^ 2) 3 q11EdgeS004G031082E0AtanP3 q11EdgeS004G031082E0AtanP4 q11EdgeS004G031082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3fa277681b0d45b4 : q11EdgeS004G031082E0AtanP5 = N3.frac (2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanP5_exact : (q11EdgeS004G031082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G031082E0AtanP5 = N3.frac (2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3fa277681b0d45b4
  have hBridge2 : q11EdgeS004G031082E0AtanP4 = N3.frac (34777046020868476498338636656246601182829000966194026390175164133102549097586401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c0c0d3b8a52edc9
  have hBridge3 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge10 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34777046020868476498338636656246601182829000966194026390175164133102549097586401 : Int) * (76793272027173056601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E0AtanP4 * (q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E0AtanP4 * (q11EdgeS004G031082E0AtanDown ^ 2)) = q11EdgeS004G031082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0AtanDown ^ 2) 4 q11EdgeS004G031082E0AtanP4 q11EdgeS004G031082E0AtanP5 q11EdgeS004G031082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5920a9d5fc16812a : q11EdgeS004G031082E0AtanP6 = N3.frac (205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanP6_exact : (q11EdgeS004G031082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G031082E0AtanP6 = N3.frac (205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5920a9d5fc16812a
  have hBridge2 : q11EdgeS004G031082E0AtanP5 = N3.frac (2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3fa277681b0d45b4
  have hBridge3 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8763177051 : Int) * (8763177051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76793272027173056601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082E0AtanDown ^ 2) = (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanDown) := pow_two q11EdgeS004G031082E0AtanDown
  have hBridge10 : (q11EdgeS004G031082E0AtanDown ^ 2) = N3.frac (76793272027173056601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2670643155382069231903167411918309800033871474840086665914573473566305702037567699860168746860883001 : Int) * (76793272027173056601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082E0AtanP5 * (q11EdgeS004G031082E0AtanDown ^ 2)) = N3.frac (205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082E0AtanP5 * (q11EdgeS004G031082E0AtanDown ^ 2)) = q11EdgeS004G031082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082E0AtanDown ^ 2) 5 q11EdgeS004G031082E0AtanP5 q11EdgeS004G031082E0AtanP6 q11EdgeS004G031082E0AtanP5_exact hBridge19
def q11EdgeS004G031082E0AtanSeries : QI := ⟨((136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261 : Rat) / (5005 * 2 ^ 520)), ((136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G031082E0AtanShifted : QI := ⟨((772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357 : Rat) / (477313995361328125 * 2 ^ 520)), ((154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G031082E0AtanPositive : QI := ⟨((360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G031082E0AtanValue : QI := ⟨((151069987173 : Rat) / 137438953472), ((604279948693 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a6f9e93175b3e04f : q11EdgeS004G031082E0AtanSeries.lo = N3.frac (136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fe437f0dfccaee8 : q11EdgeS004G031082E0AtanSeries.hi = N3.frac (136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanSeries_exact : atser q11EdgeS004G031082E0AtanRatio = q11EdgeS004G031082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082E0AtanRatio q11EdgeS004G031082E0AtanDown q11EdgeS004G031082E0AtanUp q11EdgeS004G031082E0AtanH0 q11EdgeS004G031082E0AtanP6 q11EdgeS004G031082E0AtanSeries
    q11EdgeS004G031082E0AtanDown_exact q11EdgeS004G031082E0AtanUp_exact q11EdgeS004G031082E0AtanH0_exact q11EdgeS004G031082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E0AtanDown = N3.frac (8763177051) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082E0AtanUp = N3.frac (2190794263) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G031082E0AtanH0 = N3.frac (994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_912aab5c4432d820
  have hBridge7 : q11EdgeS004G031082E0AtanP6 = N3.frac (205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5920a9d5fc16812a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8763177051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8763177051 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G031082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8763177051 : Int) * (994145153421756678745770292152010576556547758540338662447083069784940212229445856270315306479462887082381024510946485924917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (8711869993828412251290913687504064487989617921426185024524313859030019573216149474115071546274860774886525740432194743746327163479767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanH0) = N3.frac (8711869993828412251290913687504064487989617921426185024524313859030019573216149474115071546274860774886525740432194743746327163479767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8763177051 : Int) * (205087426318763044070641217743984169289501615565009313142139991916204206239712292761712168680256679599831286859011739601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1797217427765237718506744742188776065625059532746714011528473878189406215149517768772029488046266291458701396474689549011071096651 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanP6) = N3.frac (1797217427765237718506744742188776065625059532746714011528473878189406215149517768772029488046266291458701396474689549011071096651) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1797217427765237718506744742188776065625059532746714011528473878189406215149517768772029488046266291458701396474689549011071096651 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1797217427765237718506744742188776065625059532746714011528473878189406215149517768772029488046266291458701396474689549011071096651 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanP6) / (13 : Rat)) = N3.frac (1797217427765237718506744742188776065625059532746714011528473878189406215149517768772029488046266291458701396474689549011071096651) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8711869993828412251290913687504064487989617921426185024524313859030019573216149474115071546274860774886525740432194743746327163479767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1797217427765237718506744742188776065625059532746714011528473878189406215149517768772029488046266291458701396474689549011071096651 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanH0) - ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanP6) / (13 : Rat))) = N3.frac (136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8711869993828412251290913687504064487989617921426185024524313859030019573216149474115071546274860774886525740432194743746327163479767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1797217427765237718506744742188776065625059532746714011528473878189406215149517768772029488046266291458701396474689549011071096651 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (136916059444646399980604845090497243964754044291215301024720753667762723840878744067387959803460303724759589744690912124767821213380552087990525712221669443531 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanH0) + ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanP6) / (13 : Rat))) = N3.frac (136916059444646399980604845090497243964754044291215301024720753667762723840878744067387959803460303724759589744690912124767821213380552087990525712221669443531) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2190794263 : Int) * 1099511627776 - (8763177051 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G031082E0AtanUp - q11EdgeS004G031082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((136916059444646399980604845090497243964754044291215301024720753667762723840878744067387959803460303724759589744690912124767821213380552087990525712221669443531 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanH0) + ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G031082E0AtanUp - q11EdgeS004G031082E0AtanDown)) = N3.frac (136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G031082E0AtanSeries.lo = N3.frac (136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6f9e93175b3e04f
  have hBridge52 : q11EdgeS004G031082E0AtanSeries.hi = N3.frac (136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fe437f0dfccaee8
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanH0) - ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanP6) / (13 : Rat))) = q11EdgeS004G031082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanH0) + ((q11EdgeS004G031082E0AtanDown * q11EdgeS004G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G031082E0AtanUp - q11EdgeS004G031082E0AtanDown)) = q11EdgeS004G031082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_01903eeed5a4e117 : q11EdgeS004G031082E0AtanShifted.lo = N3.frac (772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d317c8f049ecb27 : q11EdgeS004G031082E0AtanShifted.hi = N3.frac (154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanShifted_exact : atanS q11EdgeS004G031082E0AtanReduced = q11EdgeS004G031082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082E0AtanReduced q11EdgeS004G031082E0AtanRatio q11EdgeS004G031082E0AtanIndex q11EdgeS004G031082E0AtanSeries q11EdgeS004G031082E0AtanShifted
    q11EdgeS004G031082E0AtanIndex_exact q11EdgeS004G031082E0AtanRatio_exact q11EdgeS004G031082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082E0AtanSeries.lo = N3.frac (136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6f9e93175b3e04f
  have hBridge9 : q11EdgeS004G031082E0AtanSeries.hi = N3.frac (136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fe437f0dfccaee8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (136916059444646399980604843706639824585521001041021849539363183136466883625908955190463073597617518059630907790228206329142776790180476802479572973696925022261 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G031082E0AtanSeries.lo) = N3.frac (772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (136916059460270751474936386208562138099868841651487034728758934277812804423803729620180886732162435770592367060345845915030461360972269206265363580179651774411 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G031082E0AtanSeries.hi) = N3.frac (154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082E0AtanShifted.lo = N3.frac (772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01903eeed5a4e117
  have hBridge21 : q11EdgeS004G031082E0AtanShifted.hi = N3.frac (154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d317c8f049ecb27
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G031082E0AtanSeries.lo) = q11EdgeS004G031082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G031082E0AtanSeries.hi) = q11EdgeS004G031082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8346d3e61f3136fe : q11EdgeS004G031082E0AtanPositive.lo = N3.frac (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ccaeea90515f8b7 : q11EdgeS004G031082E0AtanPositive.hi = N3.frac (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082E0AtanPositive_exact : atanP q11EdgeS004G031082E0AtanMagnitude = q11EdgeS004G031082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082E0AtanMagnitude q11EdgeS004G031082E0AtanReduced q11EdgeS004G031082E0AtanShifted q11EdgeS004G031082E0AtanPositive
    q11EdgeS004G031082E0AtanReduced_exact q11EdgeS004G031082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E0AtanMagnitude = N3.frac (11823704168072697970801) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (11823704168072697970801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5793586205422697970800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082E0AtanShifted.lo = N3.frac (772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01903eeed5a4e117
  have hBridge24 : q11EdgeS004G031082E0AtanShifted.hi = N3.frac (154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d317c8f049ecb27
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (154533209428758041048374163479283524335939461836020303104095146786956064830705734245997467045962602097636805867360789348982631772004126573651218842796471824398918277843326559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082E0AtanShifted.hi) = N3.frac (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (772666047142300150967167724950433814657021790442292680327260124100113638802642858543417202502094890677946319836407892514250014882850740247118123443961681779265884408912056357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082E0AtanShifted.lo) = N3.frac (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082E0AtanPositive.lo = N3.frac (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8346d3e61f3136fe
  have hBridge46 : q11EdgeS004G031082E0AtanPositive.hi = N3.frac (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ccaeea90515f8b7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082E0AtanShifted.hi) = q11EdgeS004G031082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082E0AtanShifted.lo) = q11EdgeS004G031082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082E0AtanValue_exact : atanI q11EdgeS004G031082E0AtanArgument = q11EdgeS004G031082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082E0AtanArgument q11EdgeS004G031082E0AtanMagnitude q11EdgeS004G031082E0AtanPositive q11EdgeS004G031082E0AtanValue
    q11EdgeS004G031082E0AtanMagnitude_exact q11EdgeS004G031082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E0AtanArgument = N3.frac (11823704168072697970801) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (11823704168072697970801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11823704168072697970801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082E0AtanPositive.lo = N3.frac (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8346d3e61f3136fe
  have hBridge10 : q11EdgeS004G031082E0AtanPositive.hi = N3.frac (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ccaeea90515f8b7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1208559897384 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18279065476068634875160278914065764371886259405259153600506632970730097778895078138967437271049525797771060234912727916708921704847714811789982639603342043786796942925758464 rfl
  have hInt13 : (360163967870364112951025139362169774706936822918022509293411127139102094151176524700860442902923783490956012488147057193466906349323253324284420534506082489900746605093251489 : Int) * 1099511627776 < ((1208559897384 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 309387334374335166313160009738376910764999609403651631826770832975692895241212844804847898970773480333032696846256035191313725675395413032848202972093195556213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G031082E0AtanPositive.lo) = N3.frac (1208559897384) 1099511627776 := root129_rdn_cert (1208559897384 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1208559897386 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91395338188533819494344122934233288635718973245886112753464379140121810678192942317800128169508254193111315626866293399659421226227390305801659398651919089444454360204443647 rfl
  have hInt17 : (1800819839353310619038020449253092775587067640544232448538693392250399925742450372839532922067839735338613155347176915351267769650815378320260639627057167988348394646063247323 : Int) * 1099511627776 ≤ (1208559897386 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1546936661063485186447257320327980087048710370798667814382922950591993154422346672401276553039606776460907469778977522140453815674988248917389268659830768910555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G031082E0AtanPositive.hi) = N3.frac (1208559897386) 1099511627776 := root129_rup_cert (1208559897386 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082E0AtanValue.lo = N3.frac (151069987173) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G031082E0AtanValue.hi = N3.frac (604279948693) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1208559897384 : Int) * 137438953472 = (151069987173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082E0AtanPositive.lo) = q11EdgeS004G031082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1208559897386 : Int) * 549755813888 = (604279948693 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082E0AtanPositive.hi) = q11EdgeS004G031082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082E0 : EV := ⟨⟨((594477444989 : Rat) / 1099511627776), ((297238722497 : Rat) / 549755813888)⟩, ⟨((804260985605 : Rat) / 1099511627776), ((402130492803 : Rat) / 549755813888)⟩, ⟨((151069987173 : Rat) / 137438953472), ((604279948693 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G031082E0AtU_exact : edge q11EdgeS004G031082E0U q11EdgeS004G031082Y = q11EdgeS004G031082E0 := by
  refine q11Edge082_exact q11EdgeS004G031082E0U q11EdgeS004G031082Y q11EdgeS004G031082E0LogArgument q11EdgeS004G031082E0AtanArgument q11EdgeS004G031082E0LogValue q11EdgeS004G031082E0AtanValue q11EdgeS004G031082E0
    q11EdgeS004G031082E0LogArgument_exact q11EdgeS004G031082E0AtanArgument_exact q11EdgeS004G031082E0LogValue_exact q11EdgeS004G031082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082E0U = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (11823704168072697970801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11823704168072697970801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082E0LogValue.lo = N3.frac (804260985605) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G031082E0LogValue.hi = N3.frac (402130492803) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (804260985605 : Int) * (1099511627776 : Int) = (804260985605 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.lo) = N3.frac (804260985605) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (402130492803 : Int) * (549755813888 : Int) = (402130492803 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.hi) = N3.frac (402130492803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082E0AtanValue.lo = N3.frac (151069987173) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G031082E0AtanValue.hi = N3.frac (604279948693) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((804260985605 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-295250642171 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.lo) - (1 : Rat)) = N3.frac (-295250642171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11823704168072697970801 : Int) * (-295250642171 : Int) * (7022349678303062352999869317120000 : Int) = (-3490956248463393391291523857248971 : Int) * 6386789826413462245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3490956248463393391291523857248971) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1371552671543566865820286976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (151069987173 : Int) * (1371552671543566865820286976 : Int) = (1423390380108144364200703125 : Int) * 1277357965282692449 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082E0AtanValue.lo) = N3.frac (1423390380108144364200703125) (1371552671543566865820286976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1371552671543566865820286976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3490956248463393391291523857248971 : Int) * 1371552671543566865820286976 + (1423390380108144364200703125 : Int) * 7022349678303062352999869317120000) * (7022349678303062352999869317120000 : Int) = (3796802497690305753416076142751029 : Int) * 7022349678303062352999869317120000 * 1371552671543566865820286976 := rfl
  have hBridge57 : ((q11EdgeS004G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E0AtanValue.lo)) = N3.frac (3796802497690305753416076142751029) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((402130492803 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-147625321085 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.hi) - (1 : Rat)) = N3.frac (-147625321085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (702234967830306235299986931712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11823704168072697970801 : Int) * (-147625321085 : Int) * (702234967830306235299986931712000 : Int) = (-349095624845156968712345115927817 : Int) * 6386789826413462245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.hi) - (1 : Rat))) = N3.frac (-349095624845156968712345115927817) (702234967830306235299986931712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (604279948693 : Int) * (5486210686174267463281147904 : Int) = (5693561520441999516119453125 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082E0AtanValue.hi) = N3.frac (5693561520441999516119453125) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (702234967830306235299986931712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (702234967830306235299986931712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-349095624845156968712345115927817 : Int) * 5486210686174267463281147904 + (5693561520441999516119453125 : Int) * 702234967830306235299986931712000) * (702234967830306235299986931712000 : Int) = (379680249771418969350944884072183 : Int) * 702234967830306235299986931712000 * 5486210686174267463281147904 := rfl
  have hBridge77 : ((q11EdgeS004G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E0AtanValue.hi)) = N3.frac (379680249771418969350944884072183) (702234967830306235299986931712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7022349678303062352999869317120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (594477444989 : Int) * 7022349678303062352999869317120000 ≤ (3796802497690305753416076142751029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2519962447931241230549442577301504 rfl
  have hInt80 : (3796802497690305753416076142751029 : Int) * 1099511627776 < ((594477444989 : Int)+1) * 7022349678303062352999869317120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4502387230371821122450426739818495 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E0AtanValue.lo))) = N3.frac (594477444989) 1099511627776 := root129_rdn_cert (594477444989 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (702234967830306235299986931712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((594477444994 : Int)-1) * 702234967830306235299986931712000 < (379680249771418969350944884072183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69123358448767639426218493739007 rfl
  have hInt84 : (379680249771418969350944884072183 : Int) * 1099511627776 ≤ (594477444994 : Int) * 702234967830306235299986931712000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633111609381538595873768437972992 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E0AtanValue.hi))) = N3.frac (594477444994) 1099511627776 := root129_rup_cert (594477444994 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082E0.g.lo = N3.frac (594477444989) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (594477444989 : Int) * 1099511627776 = (594477444989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E0AtanValue.lo))) = q11EdgeS004G031082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082E0.g.hi = N3.frac (297238722497) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (594477444994 : Int) * 549755813888 = (297238722497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082E0AtanValue.hi))) = q11EdgeS004G031082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082E0.l.lo = N3.frac (804260985605) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (804260985605 : Int) * 1099511627776 = (804260985605 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.lo) = q11EdgeS004G031082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082E0.l.hi = N3.frac (402130492803) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (402130492803 : Int) * 549755813888 = (402130492803 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082E0LogValue.hi) = q11EdgeS004G031082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082E0.a.lo = N3.frac (151069987173) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (151069987173 : Int) * 137438953472 = (151069987173 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G031082E0AtanValue.lo = q11EdgeS004G031082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082E0.a.hi = N3.frac (604279948693) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (604279948693 : Int) * 549755813888 = (604279948693 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G031082E0AtanValue.hi = q11EdgeS004G031082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082E0_exact : edge (q11EdgeS004G031082X) q11EdgeS004G031082Y = q11EdgeS004G031082E0 := by
  rw [q11EdgeS004G031082E0U_exact]
  exact q11EdgeS004G031082E0AtU_exact

end Li2Lean.P0.Q11Data
end
