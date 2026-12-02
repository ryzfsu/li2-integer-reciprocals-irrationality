/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G036.Coordinates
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
def q11EdgeS000G036082E2U : Rat := ((80942789274665380201 : Rat) / 200156827609215245000)
def q11EdgeS000G036082E2LogArgument : Rat := ((6716219068660018166769712258959882800401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082E2AtanArgument : Rat := ((80942789274665380201 : Rat) / 12825128970000000000)
theorem q11EdgeS000G036082E2U_exact : q11EdgeS000G036082X - 2 = q11EdgeS000G036082E2U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 1 - (2 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (80942789274665380201 : Int) * 200156827609215245000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082X - (2 : Rat)) = N3.frac (80942789274665380201) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082E2U = N3.frac (80942789274665380201) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80942789274665380201 : Int) * 200156827609215245000 = (80942789274665380201 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X - (2 : Rat)) = q11EdgeS000G036082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082E2LogArgument_exact : q11EdgeS000G036082E2U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082E2LogArgument := by
  have hBridge1 : q11EdgeS000G036082E2U = N3.frac (80942789274665380201) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80942789274665380201 : Int) * (80942789274665380201 : Int) * (40062755638585110169598444740410025000000 : Int) = (6551735135562884905869712258959882800401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082E2U * q11EdgeS000G036082E2U) = N3.frac (6551735135562884905869712258959882800401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2U ^ 2) = (q11EdgeS000G036082E2U * q11EdgeS000G036082E2U) := pow_two q11EdgeS000G036082E2U
  have hBridge8 : (q11EdgeS000G036082E2U ^ 2) = N3.frac (6551735135562884905869712258959882800401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6551735135562884905869712258959882800401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (6716219068660018166769712258959882800401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082E2U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (6716219068660018166769712258959882800401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082E2LogArgument = N3.frac (6716219068660018166769712258959882800401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6716219068660018166769712258959882800401 : Int) * 40062755638585110169598444740410025000000 = (6716219068660018166769712258959882800401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082E2U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082E2AtanArgument_exact : q11EdgeS000G036082E2U / q11EdgeS000G036082Y = q11EdgeS000G036082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G036082E2U = N3.frac (80942789274665380201) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (80942789274665380201 : Int) * 40031365521843049 * (12825128970000000000 : Int) = (80942789274665380201 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082E2U / q11EdgeS000G036082Y) = N3.frac (80942789274665380201) (12825128970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082E2AtanArgument = N3.frac (80942789274665380201) (12825128970000000000) := rfl
  have hInt10 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80942789274665380201 : Int) * 12825128970000000000 = (80942789274665380201 : Int) * 12825128970000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082E2U / q11EdgeS000G036082Y) = q11EdgeS000G036082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082E2LogK : Int := -2
def q11EdgeS000G036082E2LogDown : Rat := ((737299353773 : Rat) / 1099511627776)
def q11EdgeS000G036082E2LogUp : Rat := ((368649676887 : Rat) / 549755813888)
def q11EdgeS000G036082E2LogY : Rat := ((-362212274003 : Rat) / 1836810981549)
theorem q11EdgeS000G036082E2LogK_exact : logRed q11EdgeS000G036082E2LogArgument = q11EdgeS000G036082E2LogK := by
  have hBridge1 : q11EdgeS000G036082E2LogArgument = N3.frac (6716219068660018166769712258959882800401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17180401561190172517227163441633343359601 : Int) * 6716219068660018166769712258959882800401 + (-2880164849703206749582439976763711952218 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082E2LogArgument.num = (6716219068660018166769712258959882800401 : Int) ∧ q11EdgeS000G036082E2LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (17180401561190172517227163441633343359601) (-2880164849703206749582439976763711952218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6716219068660018166769712258959882800401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6716219068660018166769712258959882800401 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6716219068660018166769712258959882800401 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6716219068660018166769712258959882800401 : Int) * 4 * (10015688909646277542399611185102506250000 : Int) = (6716219068660018166769712258959882800401 : Int) * 40062755638585110169598444740410025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G036082E2LogArgument / pow2z (-2 : Int)) = N3.frac (6716219068660018166769712258959882800401) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (10015688909646277542399611185102506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10015688909646277542399611185102506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (6716219068660018166769712258959882800401 : Int) * 3 ≤ (4 : Int) * 10015688909646277542399611185102506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19914098432605055669289307963530376598797 rfl
  have hBridge43 : (q11EdgeS000G036082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10015688909646277542399611185102506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10015688909646277542399611185102506249999 rfl
  have hInt46 : (2 : Int) * 10015688909646277542399611185102506250000 ≤ (6716219068660018166769712258959882800401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117279386687499415509914406674635901203 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS000G036082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6716219068660018166769712258959882800401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G036082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS000G036082E2LogDown_exact : rdn (q11EdgeS000G036082E2LogArgument / pow2z q11EdgeS000G036082E2LogK) = q11EdgeS000G036082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G036082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G036082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G036082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G036082E2LogArgument = N3.frac (6716219068660018166769712258959882800401) (40062755638585110169598444740410025000000) := rfl
  have hInt11 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6716219068660018166769712258959882800401 : Int) * 4 * (10015688909646277542399611185102506250000 : Int) = (6716219068660018166769712258959882800401 : Int) * 40062755638585110169598444740410025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082E2LogArgument / pow2z q11EdgeS000G036082E2LogK) = N3.frac (6716219068660018166769712258959882800401) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10015688909646277542399611185102506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (737299353773 : Int) * 10015688909646277542399611185102506250000 ≤ (6716219068660018166769712258959882800401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8983863648461823081582235663395234288176 rfl
  have hInt19 : (6716219068660018166769712258959882800401 : Int) * 1099511627776 < ((737299353773 : Int)+1) * 10015688909646277542399611185102506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031825261184454460817375521707271961823 rfl
  have hBridge20 : (rdn (q11EdgeS000G036082E2LogArgument / pow2z q11EdgeS000G036082E2LogK)) = N3.frac (737299353773) 1099511627776 := root129_rdn_cert (737299353773 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G036082E2LogDown = N3.frac (737299353773) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (737299353773 : Int) * 1099511627776 = (737299353773 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G036082E2LogArgument / pow2z q11EdgeS000G036082E2LogK)) = q11EdgeS000G036082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G036082E2LogUp_exact : rup (q11EdgeS000G036082E2LogArgument / pow2z q11EdgeS000G036082E2LogK) = q11EdgeS000G036082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G036082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G036082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G036082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G036082E2LogArgument = N3.frac (6716219068660018166769712258959882800401) (40062755638585110169598444740410025000000) := rfl
  have hInt18 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6716219068660018166769712258959882800401 : Int) * 4 * (10015688909646277542399611185102506250000 : Int) = (6716219068660018166769712258959882800401 : Int) * 40062755638585110169598444740410025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G036082E2LogArgument / pow2z q11EdgeS000G036082E2LogK) = N3.frac (6716219068660018166769712258959882800401) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10015688909646277542399611185102506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((737299353774 : Int)-1) * 10015688909646277542399611185102506250000 < (6716219068660018166769712258959882800401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8983863648461823081582235663395234288175 rfl
  have hInt26 : (6716219068660018166769712258959882800401 : Int) * 1099511627776 ≤ (737299353774 : Int) * 10015688909646277542399611185102506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031825261184454460817375521707271961824 rfl
  have hBridge27 : (rup (q11EdgeS000G036082E2LogArgument / pow2z q11EdgeS000G036082E2LogK)) = N3.frac (737299353774) 1099511627776 := root129_rup_cert (737299353774 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G036082E2LogUp = N3.frac (368649676887) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (737299353774 : Int) * 549755813888 = (368649676887 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G036082E2LogArgument / pow2z q11EdgeS000G036082E2LogK)) = q11EdgeS000G036082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G036082E2LogY_exact : logCoordinate q11EdgeS000G036082E2LogDown = q11EdgeS000G036082E2LogY := by
  have hBridge1 : q11EdgeS000G036082E2LogDown = N3.frac (737299353773) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737299353773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-362212274003 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082E2LogDown - (1 : Rat)) = N3.frac (-362212274003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((737299353773 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1836810981549 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082E2LogDown + (1 : Rat)) = N3.frac (1836810981549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-362212274003 : Int) * 1099511627776 * (1836810981549 : Int) = (-362212274003 : Int) * 1099511627776 * (1836810981549 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082E2LogDown - (1 : Rat)) / (q11EdgeS000G036082E2LogDown + (1 : Rat))) = N3.frac (-362212274003) (1836810981549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082E2LogDown = ((q11EdgeS000G036082E2LogDown - (1 : Rat)) / (q11EdgeS000G036082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082E2LogDown = N3.frac (-362212274003) (1836810981549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt23 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-362212274003 : Int) * 1836810981549 = (-362212274003 : Int) * 1836810981549 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082E2LogDown = q11EdgeS000G036082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082E2LogH0 : Rat := ((170542240493780089177191710842279550763073416277610661476198163605657091558825744310741241228256185652429544432996215011212652 : Rat) / 168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385)
def q11EdgeS000G036082E2LogH1 : Rat := ((17027669634636594732411951617508455902015386579383164247795825086505374427632948002110765669126288363 : Rat) / 49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385)
def q11EdgeS000G036082E2LogH2 : Rat := ((3041880258328084148711741530796497442833603637559063480147659018134614937952 : Rat) / 14785892102616336350411887751212623264615219466716886853123519132864713307385)
def q11EdgeS000G036082E2LogH3 : Rat := ((129120887802195561337399596706069628460673994137255 : Rat) / 876493286488363201167009868257260672921089411387677)
def q11EdgeS000G036082E2LogH4 : Rat := ((4254822220474980905514388 : Rat) / 37112620401329009002833411)
def q11EdgeS000G036082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082E2LogP1 : Rat := ((131197731438424349644009 : Rat) / 3373874581939000818439401)
def q11EdgeS000G036082E2LogP2 : Rat := ((17212844734588920969105187447930254565029592081 : Rat) / 11383029694654067547623504782561826921053109238801)
def q11EdgeS000G036082E2LogP3 : Rat := ((2258286180779893907170374076668397368958530347114260597018122835492729 : Rat) / 38404914552250224286784124029123696791208362251212693124996153591856398201)
def q11EdgeS000G036082E2LogP4 : Rat := ((296282023857065541159955632818230156126432658736127784687410983074662009975877075221257910561 : Rat) / 129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601)
def q11EdgeS000G036082E2LogP5 : Rat := ((38871529396032120939218005921972107203661172618012477792598622146260306539448006921580779621862786825973735511479049 : Rat) / 437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001)
def q11EdgeS000G036082E2LogP6 : Rat := ((5099856474301439665466351871982476499772715413009261625828202185966308096844844229472582227704354471092420749699718446564722517976211867441 : Rat) / 1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401)
theorem q11EdgeS000G036082E2LogH6_exact : hsum (q11EdgeS000G036082E2LogY ^ 2) 6 0 = q11EdgeS000G036082E2LogH6 := by
  have hBridge1 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt2 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge6 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge8 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082E2LogH5_exact : hsum (q11EdgeS000G036082E2LogY ^ 2) 5 1 = q11EdgeS000G036082E2LogH5 := by
  have hBridge1 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt2 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge6 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge8 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131197731438424349644009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3373874581939000818439401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH6)) = q11EdgeS000G036082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 5 0 q11EdgeS000G036082E2LogH6 q11EdgeS000G036082E2LogH5 q11EdgeS000G036082E2LogH6_exact hBridge32
theorem q11EdgeS000G036082E2LogH4_exact : hsum (q11EdgeS000G036082E2LogY ^ 2) 4 2 = q11EdgeS000G036082E2LogH4 := by
  have hBridge1 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt2 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge6 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge8 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E2LogH4 = N3.frac (4254822220474980905514388) (37112620401329009002833411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37112620401329009002833411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131197731438424349644009 : Int) * (1 : Int) * (37112620401329009002833411 : Int) = (131197731438424349644009 : Int) * 3373874581939000818439401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH5) = N3.frac (131197731438424349644009) (37112620401329009002833411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37112620401329009002833411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37112620401329009002833411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37112620401329009002833411 + (131197731438424349644009 : Int) * 9) * (37112620401329009002833411 : Int) = (4254822220474980905514388 : Int) * 9 * 37112620401329009002833411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH5)) = N3.frac (4254822220474980905514388) (37112620401329009002833411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37112620401329009002833411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37112620401329009002833411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4254822220474980905514388 : Int) * 37112620401329009002833411 = (4254822220474980905514388 : Int) * 37112620401329009002833411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH5)) = q11EdgeS000G036082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 4 1 q11EdgeS000G036082E2LogH5 q11EdgeS000G036082E2LogH4 q11EdgeS000G036082E2LogH5_exact hBridge32
theorem q11EdgeS000G036082E2LogH3_exact : hsum (q11EdgeS000G036082E2LogY ^ 2) 3 3 = q11EdgeS000G036082E2LogH3 := by
  have hBridge1 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt2 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge6 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge8 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E2LogH3 = N3.frac (129120887802195561337399596706069628460673994137255) (876493286488363201167009868257260672921089411387677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E2LogH4 = N3.frac (4254822220474980905514388) (37112620401329009002833411) := rfl
  have hInt19 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37112620401329009002833411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125213326641194743023858552608180096131584201626811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131197731438424349644009 : Int) * (4254822220474980905514388 : Int) * (125213326641194743023858552608180096131584201626811 : Int) = (558223023000116901934434871127076047012827501492 : Int) * 3373874581939000818439401 * 37112620401329009002833411 := rfl
  have hBridge23 : ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH4) = N3.frac (558223023000116901934434871127076047012827501492) (125213326641194743023858552608180096131584201626811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125213326641194743023858552608180096131584201626811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (876493286488363201167009868257260672921089411387677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125213326641194743023858552608180096131584201626811 + (558223023000116901934434871127076047012827501492 : Int) * 7) * (876493286488363201167009868257260672921089411387677 : Int) = (129120887802195561337399596706069628460673994137255 : Int) * 7 * 125213326641194743023858552608180096131584201626811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH4)) = N3.frac (129120887802195561337399596706069628460673994137255) (876493286488363201167009868257260672921089411387677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (876493286488363201167009868257260672921089411387677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (876493286488363201167009868257260672921089411387677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129120887802195561337399596706069628460673994137255 : Int) * 876493286488363201167009868257260672921089411387677 = (129120887802195561337399596706069628460673994137255 : Int) * 876493286488363201167009868257260672921089411387677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH4)) = q11EdgeS000G036082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 3 2 q11EdgeS000G036082E2LogH4 q11EdgeS000G036082E2LogH3 q11EdgeS000G036082E2LogH4_exact hBridge32
theorem q11EdgeS000G036082E2LogH2_exact : hsum (q11EdgeS000G036082E2LogY ^ 2) 2 4 = q11EdgeS000G036082E2LogH2 := by
  have hBridge1 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt2 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge6 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge8 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E2LogH2 = N3.frac (3041880258328084148711741530796497442833603637559063480147659018134614937952) (14785892102616336350411887751212623264615219466716886853123519132864713307385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E2LogH3 = N3.frac (129120887802195561337399596706069628460673994137255) (876493286488363201167009868257260672921089411387677) := rfl
  have hInt19 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (876493286488363201167009868257260672921089411387677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2957178420523267270082377550242524652923043893343377370624703826572942661477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131197731438424349644009 : Int) * (129120887802195561337399596706069628460673994137255 : Int) * (2957178420523267270082377550242524652923043893343377370624703826572942661477 : Int) = (16940367560963375725872796110794557982111948843137221904591038312334455295 : Int) * 3373874581939000818439401 * 876493286488363201167009868257260672921089411387677 := rfl
  have hBridge23 : ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH3) = N3.frac (16940367560963375725872796110794557982111948843137221904591038312334455295) (2957178420523267270082377550242524652923043893343377370624703826572942661477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2957178420523267270082377550242524652923043893343377370624703826572942661477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14785892102616336350411887751212623264615219466716886853123519132864713307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2957178420523267270082377550242524652923043893343377370624703826572942661477 + (16940367560963375725872796110794557982111948843137221904591038312334455295 : Int) * 5) * (14785892102616336350411887751212623264615219466716886853123519132864713307385 : Int) = (3041880258328084148711741530796497442833603637559063480147659018134614937952 : Int) * 5 * 2957178420523267270082377550242524652923043893343377370624703826572942661477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH3)) = N3.frac (3041880258328084148711741530796497442833603637559063480147659018134614937952) (14785892102616336350411887751212623264615219466716886853123519132864713307385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14785892102616336350411887751212623264615219466716886853123519132864713307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14785892102616336350411887751212623264615219466716886853123519132864713307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3041880258328084148711741530796497442833603637559063480147659018134614937952 : Int) * 14785892102616336350411887751212623264615219466716886853123519132864713307385 = (3041880258328084148711741530796497442833603637559063480147659018134614937952 : Int) * 14785892102616336350411887751212623264615219466716886853123519132864713307385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH3)) = q11EdgeS000G036082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 2 3 q11EdgeS000G036082E2LogH3 q11EdgeS000G036082E2LogH2 q11EdgeS000G036082E2LogH3_exact hBridge32
theorem q11EdgeS000G036082E2LogH1_exact : hsum (q11EdgeS000G036082E2LogY ^ 2) 1 5 = q11EdgeS000G036082E2LogH1 := by
  have hBridge1 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt2 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge6 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge8 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E2LogH1 = N3.frac (17027669634636594732411951617508455902015386579383164247795825086505374427632948002110765669126288363) (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E2LogH2 = N3.frac (3041880258328084148711741530796497442833603637559063480147659018134614937952) (14785892102616336350411887751212623264615219466716886853123519132864713307385) := rfl
  have hInt19 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14785892102616336350411887751212623264615219466716886853123519132864713307385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131197731438424349644009 : Int) * (3041880258328084148711741530796497442833603637559063480147659018134614937952 : Int) * (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 : Int) = (399087789199972867840487446500742701070488802162304418863027008495136074104069672059136224823529568 : Int) * 3373874581939000818439401 * 14785892102616336350411887751212623264615219466716886853123519132864713307385 := rfl
  have hBridge23 : ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH2) = N3.frac (399087789199972867840487446500742701070488802162304418863027008495136074104069672059136224823529568) (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 + (399087789199972867840487446500742701070488802162304418863027008495136074104069672059136224823529568 : Int) * 3) * (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 : Int) = (17027669634636594732411951617508455902015386579383164247795825086505374427632948002110765669126288363 : Int) * 3 * 49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH2)) = N3.frac (17027669634636594732411951617508455902015386579383164247795825086505374427632948002110765669126288363) (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17027669634636594732411951617508455902015386579383164247795825086505374427632948002110765669126288363 : Int) * 49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 = (17027669634636594732411951617508455902015386579383164247795825086505374427632948002110765669126288363 : Int) * 49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH2)) = q11EdgeS000G036082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 1 4 q11EdgeS000G036082E2LogH2 q11EdgeS000G036082E2LogH1 q11EdgeS000G036082E2LogH2_exact hBridge32
theorem q11EdgeS000G036082E2LogH0_exact : hsum (q11EdgeS000G036082E2LogY ^ 2) 0 6 = q11EdgeS000G036082E2LogH0 := by
  have hBridge1 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt2 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge6 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge8 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082E2LogH0 = N3.frac (170542240493780089177191710842279550763073416277610661476198163605657091558825744310741241228256185652429544432996215011212652) (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082E2LogH1 = N3.frac (17027669634636594732411951617508455902015386579383164247795825086505374427632948002110765669126288363) (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385) := rfl
  have hInt19 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131197731438424349644009 : Int) * (17027669634636594732411951617508455902015386579383164247795825086505374427632948002110765669126288363 : Int) * (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 : Int) = (2233991627747265223977589600366107112409507376379229354961561705124315366738595465289378185003796059946898815142902529367267 : Int) * 3373874581939000818439401 * 49885745536309865593714392513023139602834693331662579486798394234030715060586634990154888332908276385 := rfl
  have hBridge23 : ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH1) = N3.frac (2233991627747265223977589600366107112409507376379229354961561705124315366738595465289378185003796059946898815142902529367267) (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 + (2233991627747265223977589600366107112409507376379229354961561705124315366738595465289378185003796059946898815142902529367267 : Int) * 1) * (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 : Int) = (170542240493780089177191710842279550763073416277610661476198163605657091558825744310741241228256185652429544432996215011212652 : Int) * 1 * 168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH1)) = N3.frac (170542240493780089177191710842279550763073416277610661476198163605657091558825744310741241228256185652429544432996215011212652) (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170542240493780089177191710842279550763073416277610661476198163605657091558825744310741241228256185652429544432996215011212652 : Int) * 168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 = (170542240493780089177191710842279550763073416277610661476198163605657091558825744310741241228256185652429544432996215011212652 : Int) * 168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082E2LogY ^ 2) * q11EdgeS000G036082E2LogH1)) = q11EdgeS000G036082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 0 5 q11EdgeS000G036082E2LogH1 q11EdgeS000G036082E2LogH0 q11EdgeS000G036082E2LogH1_exact hBridge32
theorem q11EdgeS000G036082E2LogP0_exact : (q11EdgeS000G036082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082E2LogP0 := by
  have hBridge1 : q11EdgeS000G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082E2LogP1_exact : (q11EdgeS000G036082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082E2LogP1 := by
  have hBridge1 : q11EdgeS000G036082E2LogP1 = N3.frac (131197731438424349644009) (3373874581939000818439401) := rfl
  have hBridge2 : q11EdgeS000G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt4 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge8 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge10 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (131197731438424349644009 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1 * 3373874581939000818439401 := rfl
  have hBridge15 : (q11EdgeS000G036082E2LogP0 * (q11EdgeS000G036082E2LogY ^ 2)) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131197731438424349644009 : Int) * 3373874581939000818439401 = (131197731438424349644009 : Int) * 3373874581939000818439401 := rfl
  have hBridge19 : (q11EdgeS000G036082E2LogP0 * (q11EdgeS000G036082E2LogY ^ 2)) = q11EdgeS000G036082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 0 q11EdgeS000G036082E2LogP0 q11EdgeS000G036082E2LogP1 q11EdgeS000G036082E2LogP0_exact hBridge19
theorem q11EdgeS000G036082E2LogP2_exact : (q11EdgeS000G036082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082E2LogP2 := by
  have hBridge1 : q11EdgeS000G036082E2LogP2 = N3.frac (17212844734588920969105187447930254565029592081) (11383029694654067547623504782561826921053109238801) := rfl
  have hBridge2 : q11EdgeS000G036082E2LogP1 = N3.frac (131197731438424349644009) (3373874581939000818439401) := rfl
  have hBridge3 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt4 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge8 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge10 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge9.trans hBridge8
  have hInt11 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11383029694654067547623504782561826921053109238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131197731438424349644009 : Int) * (131197731438424349644009 : Int) * (11383029694654067547623504782561826921053109238801 : Int) = (17212844734588920969105187447930254565029592081 : Int) * 3373874581939000818439401 * 3373874581939000818439401 := rfl
  have hBridge15 : (q11EdgeS000G036082E2LogP1 * (q11EdgeS000G036082E2LogY ^ 2)) = N3.frac (17212844734588920969105187447930254565029592081) (11383029694654067547623504782561826921053109238801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11383029694654067547623504782561826921053109238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11383029694654067547623504782561826921053109238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17212844734588920969105187447930254565029592081 : Int) * 11383029694654067547623504782561826921053109238801 = (17212844734588920969105187447930254565029592081 : Int) * 11383029694654067547623504782561826921053109238801 := rfl
  have hBridge19 : (q11EdgeS000G036082E2LogP1 * (q11EdgeS000G036082E2LogY ^ 2)) = q11EdgeS000G036082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 1 q11EdgeS000G036082E2LogP1 q11EdgeS000G036082E2LogP2 q11EdgeS000G036082E2LogP1_exact hBridge19
theorem q11EdgeS000G036082E2LogP3_exact : (q11EdgeS000G036082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082E2LogP3 := by
  have hBridge1 : q11EdgeS000G036082E2LogP3 = N3.frac (2258286180779893907170374076668397368958530347114260597018122835492729) (38404914552250224286784124029123696791208362251212693124996153591856398201) := rfl
  have hBridge2 : q11EdgeS000G036082E2LogP2 = N3.frac (17212844734588920969105187447930254565029592081) (11383029694654067547623504782561826921053109238801) := rfl
  have hBridge3 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt4 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge8 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge10 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge9.trans hBridge8
  have hInt11 : (11383029694654067547623504782561826921053109238801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38404914552250224286784124029123696791208362251212693124996153591856398201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17212844734588920969105187447930254565029592081 : Int) * (131197731438424349644009 : Int) * (38404914552250224286784124029123696791208362251212693124996153591856398201 : Int) = (2258286180779893907170374076668397368958530347114260597018122835492729 : Int) * 11383029694654067547623504782561826921053109238801 * 3373874581939000818439401 := rfl
  have hBridge15 : (q11EdgeS000G036082E2LogP2 * (q11EdgeS000G036082E2LogY ^ 2)) = N3.frac (2258286180779893907170374076668397368958530347114260597018122835492729) (38404914552250224286784124029123696791208362251212693124996153591856398201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38404914552250224286784124029123696791208362251212693124996153591856398201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38404914552250224286784124029123696791208362251212693124996153591856398201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2258286180779893907170374076668397368958530347114260597018122835492729 : Int) * 38404914552250224286784124029123696791208362251212693124996153591856398201 = (2258286180779893907170374076668397368958530347114260597018122835492729 : Int) * 38404914552250224286784124029123696791208362251212693124996153591856398201 := rfl
  have hBridge19 : (q11EdgeS000G036082E2LogP2 * (q11EdgeS000G036082E2LogY ^ 2)) = q11EdgeS000G036082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 2 q11EdgeS000G036082E2LogP2 q11EdgeS000G036082E2LogP3 q11EdgeS000G036082E2LogP2_exact hBridge19
theorem q11EdgeS000G036082E2LogP4_exact : (q11EdgeS000G036082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082E2LogP4 := by
  have hBridge1 : q11EdgeS000G036082E2LogP4 = N3.frac (296282023857065541159955632818230156126432658736127784687410983074662009975877075221257910561) (129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601) := rfl
  have hBridge2 : q11EdgeS000G036082E2LogP3 = N3.frac (2258286180779893907170374076668397368958530347114260597018122835492729) (38404914552250224286784124029123696791208362251212693124996153591856398201) := rfl
  have hBridge3 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt4 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge8 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge10 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge9.trans hBridge8
  have hInt11 : (38404914552250224286784124029123696791208362251212693124996153591856398201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2258286180779893907170374076668397368958530347114260597018122835492729 : Int) * (131197731438424349644009 : Int) * (129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601 : Int) = (296282023857065541159955632818230156126432658736127784687410983074662009975877075221257910561 : Int) * 38404914552250224286784124029123696791208362251212693124996153591856398201 * 3373874581939000818439401 := rfl
  have hBridge15 : (q11EdgeS000G036082E2LogP3 * (q11EdgeS000G036082E2LogY ^ 2)) = N3.frac (296282023857065541159955632818230156126432658736127784687410983074662009975877075221257910561) (129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296282023857065541159955632818230156126432658736127784687410983074662009975877075221257910561 : Int) * 129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601 = (296282023857065541159955632818230156126432658736127784687410983074662009975877075221257910561 : Int) * 129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601 := rfl
  have hBridge19 : (q11EdgeS000G036082E2LogP3 * (q11EdgeS000G036082E2LogY ^ 2)) = q11EdgeS000G036082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 3 q11EdgeS000G036082E2LogP3 q11EdgeS000G036082E2LogP4 q11EdgeS000G036082E2LogP3_exact hBridge19
theorem q11EdgeS000G036082E2LogP5_exact : (q11EdgeS000G036082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082E2LogP5 := by
  have hBridge1 : q11EdgeS000G036082E2LogP5 = N3.frac (38871529396032120939218005921972107203661172618012477792598622146260306539448006921580779621862786825973735511479049) (437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001) := rfl
  have hBridge2 : q11EdgeS000G036082E2LogP4 = N3.frac (296282023857065541159955632818230156126432658736127784687410983074662009975877075221257910561) (129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601) := rfl
  have hBridge3 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt4 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge8 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge10 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge9.trans hBridge8
  have hInt11 : (129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (296282023857065541159955632818230156126432658736127784687410983074662009975877075221257910561 : Int) * (131197731438424349644009 : Int) * (437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001 : Int) = (38871529396032120939218005921972107203661172618012477792598622146260306539448006921580779621862786825973735511479049 : Int) * 129573365029376274269388032501358804163206995666656050615060764244235623533991259714688021643917601 * 3373874581939000818439401 := rfl
  have hBridge15 : (q11EdgeS000G036082E2LogP4 * (q11EdgeS000G036082E2LogY ^ 2)) = N3.frac (38871529396032120939218005921972107203661172618012477792598622146260306539448006921580779621862786825973735511479049) (437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38871529396032120939218005921972107203661172618012477792598622146260306539448006921580779621862786825973735511479049 : Int) * 437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001 = (38871529396032120939218005921972107203661172618012477792598622146260306539448006921580779621862786825973735511479049 : Int) * 437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001 := rfl
  have hBridge19 : (q11EdgeS000G036082E2LogP4 * (q11EdgeS000G036082E2LogY ^ 2)) = q11EdgeS000G036082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 4 q11EdgeS000G036082E2LogP4 q11EdgeS000G036082E2LogP5 q11EdgeS000G036082E2LogP4_exact hBridge19
theorem q11EdgeS000G036082E2LogP6_exact : (q11EdgeS000G036082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082E2LogP6 := by
  have hBridge1 : q11EdgeS000G036082E2LogP6 = N3.frac (5099856474301439665466351871982476499772715413009261625828202185966308096844844229472582227704354471092420749699718446564722517976211867441) (1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401) := rfl
  have hBridge2 : q11EdgeS000G036082E2LogP5 = N3.frac (38871529396032120939218005921972107203661172618012477792598622146260306539448006921580779621862786825973735511479049) (437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001) := rfl
  have hBridge3 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hInt4 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge8 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge10 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge9.trans hBridge8
  have hInt11 : (437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38871529396032120939218005921972107203661172618012477792598622146260306539448006921580779621862786825973735511479049 : Int) * (131197731438424349644009 : Int) * (1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401 : Int) = (5099856474301439665466351871982476499772715413009261625828202185966308096844844229472582227704354471092420749699718446564722517976211867441 : Int) * 437164282768916425852504211017956996495230932210990732782432732209176042057369217780394449462993219720734144461956655797001 * 3373874581939000818439401 := rfl
  have hBridge15 : (q11EdgeS000G036082E2LogP5 * (q11EdgeS000G036082E2LogY ^ 2)) = N3.frac (5099856474301439665466351871982476499772715413009261625828202185966308096844844229472582227704354471092420749699718446564722517976211867441) (1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5099856474301439665466351871982476499772715413009261625828202185966308096844844229472582227704354471092420749699718446564722517976211867441 : Int) * 1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401 = (5099856474301439665466351871982476499772715413009261625828202185966308096844844229472582227704354471092420749699718446564722517976211867441 : Int) * 1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401 := rfl
  have hBridge19 : (q11EdgeS000G036082E2LogP5 * (q11EdgeS000G036082E2LogY ^ 2)) = q11EdgeS000G036082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2LogY ^ 2) 5 q11EdgeS000G036082E2LogP5 q11EdgeS000G036082E2LogP6 q11EdgeS000G036082E2LogP5_exact hBridge19
def q11EdgeS000G036082E2LogPositive : QI := ⟨((-1963641740719 : Rat) / 1099511627776), ((-1963641737597 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082E2LogPositive_exact : logPos q11EdgeS000G036082E2LogArgument q11EdgeS000G036082E2LogK = q11EdgeS000G036082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082E2LogArgument q11EdgeS000G036082E2LogK q11EdgeS000G036082E2LogDown q11EdgeS000G036082E2LogUp q11EdgeS000G036082E2LogY q11EdgeS000G036082E2LogH0 q11EdgeS000G036082E2LogP6 q11EdgeS000G036082E2LogPositive
    q11EdgeS000G036082E2LogDown_exact q11EdgeS000G036082E2LogUp_exact q11EdgeS000G036082E2LogY_exact q11EdgeS000G036082E2LogH0_exact q11EdgeS000G036082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E2LogDown = N3.frac (737299353773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082E2LogUp = N3.frac (368649676887) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G036082E2LogY = N3.frac (-362212274003) (1836810981549) := rfl
  have hBridge7 : q11EdgeS000G036082E2LogH0 = N3.frac (170542240493780089177191710842279550763073416277610661476198163605657091558825744310741241228256185652429544432996215011212652) (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385) := rfl
  have hBridge8 : q11EdgeS000G036082E2LogP6 = N3.frac (5099856474301439665466351871982476499772715413009261625828202185966308096844844229472582227704354471092420749699718446564722517976211867441) (1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (737299353773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737299353772 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1836810981549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1836810981548 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-362212274003 : Int) * 1 < (0 : Int) * 1836810981549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362212274002 rfl
  have hBridge16 : q11EdgeS000G036082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082E2LogY) = N3.frac (362212274003) (1836810981549) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-362212274003) (1836810981549))
  have hInt18 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-362212274003 : Int) * (170542240493780089177191710842279550763073416277610661476198163605657091558825744310741241228256185652429544432996215011212652 : Int) * (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 : Int) = (-61772492742818595678274738785664106558118095991151193228770765698657688888565448891212624843801449783417447470816888305903258823524285956 : Int) * 1836810981549 * 168308248866032823953214121241913443650663908901231432121236601900532776192087148845451863043252389592482645617853312481845385 := rfl
  have hBridge22 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0) = N3.frac (-61772492742818595678274738785664106558118095991151193228770765698657688888565448891212624843801449783417447470816888305903258823524285956) (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61772492742818595678274738785664106558118095991151193228770765698657688888565448891212624843801449783417447470816888305903258823524285956 : Int) * (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 : Int) = (-123544985485637191356549477571328213116236191982302386457541531397315377777130897782425249687602899566834894941633776611806517647048571912 : Int) * 1 * 309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) = N3.frac (-123544985485637191356549477571328213116236191982302386457541531397315377777130897782425249687602899566834894941633776611806517647048571912) (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2709181326869137787222049283180720744189395382545824730451596798208284143389628334890371135055618295948805515491340890751399894041374745856341900350823663365149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (362212274003 : Int) * (5099856474301439665466351871982476499772715413009261625828202185966308096844844229472582227704354471092420749699718446564722517976211867441 : Int) * (2709181326869137787222049283180720744189395382545824730451596798208284143389628334890371135055618295948805515491340890751399894041374745856341900350823663365149 : Int) = (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323 : Int) * 1836810981549 * 1474937461765641045409621464611027692956688165134942062823237012060484313801269923164442333676542548261466244193689259466085743416237597460676036401 := rfl
  have hBridge32 : ((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) = N3.frac (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323) (2709181326869137787222049283180720744189395382545824730451596798208284143389628334890371135055618295948805515491340890751399894041374745856341900350823663365149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1836810981549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-362212274003 : Int) * (-362212274003 : Int) * (3373874581939000818439401 : Int) = (131197731438424349644009 : Int) * 1836810981549 * 1836810981549 := rfl
  have hBridge37 : (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) = N3.frac (131197731438424349644009) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082E2LogY ^ 2) = (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogY) := pow_two q11EdgeS000G036082E2LogY
  have hBridge39 : (q11EdgeS000G036082E2LogY ^ 2) = N3.frac (131197731438424349644009) (3373874581939000818439401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3373874581939000818439401 - (131197731438424349644009 : Int) * 1) * (3373874581939000818439401 : Int) = (3242676850500576468795392 : Int) * 1 * 3373874581939000818439401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2)) = N3.frac (3242676850500576468795392) (3373874581939000818439401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2709181326869137787222049283180720744189395382545824730451596798208284143389628334890371135055618295948805515491340890751399894041374745856341900350823663365149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3373874581939000818439401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2603831102517793611982981004094013455690666001603253751325883512795427459764317784588016640460941575229781714937531593420989784357961563418231444187816507998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3242676850500576468795392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323 : Int) * 3373874581939000818439401 * (2603831102517793611982981004094013455690666001603253751325883512795427459764317784588016640460941575229781714937531593420989784357961563418231444187816507998208 : Int) = (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323 : Int) * 2709181326869137787222049283180720744189395382545824730451596798208284143389628334890371135055618295948805515491340890751399894041374745856341900350823663365149 * (3242676850500576468795392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))) = N3.frac (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323) (2603831102517793611982981004094013455690666001603253751325883512795427459764317784588016640460941575229781714937531593420989784357961563418231444187816507998208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2603831102517793611982981004094013455690666001603253751325883512795427459764317784588016640460941575229781714937531593420989784357961563418231444187816507998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323 : Int) * (1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104 : Int) = (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323 : Int) * 1 * 2603831102517793611982981004094013455690666001603253751325883512795427459764317784588016640460941575229781714937531593420989784357961563418231444187816507998208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2)))) = N3.frac (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323) (1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G036082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G036082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G036082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G036082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((368649676887 : Int) * 1099511627776 - (737299353773 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G036082E2LogUp - q11EdgeS000G036082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (737299353773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (737299353773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (737299353773 : Int) = (1 : Int) * 1099511627776 * (737299353773 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082E2LogUp - q11EdgeS000G036082E2LogDown) / q11EdgeS000G036082E2LogDown) = N3.frac (1) (737299353773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (501237487234675270306723843288097590220453205308626347130232576213119786004631173533193203288731253231732980125474831733540533488907600958009553006154677789655040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-123544985485637191356549477571328213116236191982302386457541531397315377777130897782425249687602899566834894941633776611806517647048571912 : Int) * 1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104 - (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323 : Int) * 309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365) * (501237487234675270306723843288097590220453205308626347130232576213119786004631173533193203288731253231732980125474831733540533488907600958009553006154677789655040 : Int) = (-200308232926036505339914592905346208637688949312849634918518821429459921908584566579623659944058308099244989378765296090054119834764073657902488014962237741099107 : Int) * 309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 * 1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) = N3.frac (-200308232926036505339914592905346208637688949312849634918518821429459921908584566579623659944058308099244989378765296090054119834764073657902488014962237741099107) (501237487234675270306723843288097590220453205308626347130232576213119786004631173533193203288731253231732980125474831733540533488907600958009553006154677789655040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (501237487234675270306723843288097590220453205308626347130232576213119786004631173533193203288731253231732980125474831733540533488907600958009553006154677789655040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (47801731799571539908096680001077422163052864580977091515563256856262186623061292031592674569008946726964281094119532750467351292505989166069941807380168704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-200308232926036505339914592905346208637688949312849634918518821429459921908584566579623659944058308099244989378765296090054119834764073657902488014962237741099107 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 501237487234675270306723843288097590220453205308626347130232576213119786004631173533193203288731253231732980125474831733540533488907600958009553006154677789655040) * (47801731799571539908096680001077422163052864580977091515563256856262186623061292031592674569008946726964281094119532750467351292505989166069941807380168704000000000000000000000 : Int) = (-85370152956139563442291590285726765964656665784956367592813467748522601290810484590510651335104421332196673042267076460803879020714328969316868167114732514894243385712372530419 : Int) * 501237487234675270306723843288097590220453205308626347130232576213119786004631173533193203288731253231732980125474831733540533488907600958009553006154677789655040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) + ((q11EdgeS000G036082E2LogK : Rat) * L2.hi)) = N3.frac (-85370152956139563442291590285726765964656665784956367592813467748522601290810484590510651335104421332196673042267076460803879020714328969316868167114732514894243385712372530419) (47801731799571539908096680001077422163052864580977091515563256856262186623061292031592674569008946726964281094119532750467351292505989166069941807380168704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-123544985485637191356549477571328213116236191982302386457541531397315377777130897782425249687602899566834894941633776611806517647048571912 : Int) * 1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104 + (1847230610645646592125270901031328756750183162400251982791198031988111949700682177823576362037197779359566047326797097939054786754863745965519806436323 : Int) * 309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365) * (167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680 : Int) = (-66769410501222978380922238989629204947855268871736199956774931560079145759246121770032794339968169776867566423966479882806784807230629285552467873837328928376799 : Int) * 309150439802411117571155548491726523310874676374380024929419569904582967503433534437763298660907139968707800409077466458079434864705801365 * 1301915551258896805991490502047006727845333000801626875662941756397713729882158892294008320230470787614890857468765796710494892178980781709115722093908253999104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) = N3.frac (-66769410501222978380922238989629204947855268871736199956774931560079145759246121770032794339968169776867566423966479882806784807230629285552467873837328928376799) (167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (737299353773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-66769410501222978380922238989629204947855268871736199956774931560079145759246121770032794339968169776867566423966479882806784807230629285552467873837328928376799 : Int) * 737299353773 + (1 : Int) * 167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680) * (167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680 : Int) = (-66769410500996368712059028757835724579436980650860084607239777032617168712035016543631364529089043058550736256950630160586055951342759311755932645843874479900639 : Int) * 167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680 * 737299353773 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) + ((q11EdgeS000G036082E2LogUp - q11EdgeS000G036082E2LogDown) / q11EdgeS000G036082E2LogDown)) = N3.frac (-66769410500996368712059028757835724579436980650860084607239777032617168712035016543631364529089043058550736256950630160586055951342759311755932645843874479900639) (167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15933910599857179969365560000359140721017621526992363838521085618754062207687097343864224856336315575654760364706510916822450430835329722023313935793389568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-66769410500996368712059028757835724579436980650860084607239777032617168712035016543631364529089043058550736256950630160586055951342759311755932645843874479900639 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680) * (15933910599857179969365560000359140721017621526992363838521085618754062207687097343864224856336315575654760364706510916822450430835329722023313935793389568000000000000000000000 : Int) = (-28456717606809062625754785033803110378315188877564064813384353346396213634630488230344046319795738721136583306159704575693749254203120446116201795183707813010668831448715783087 : Int) * 167079162411558423435574614429365863406817735102875449043410858737706595334877057844397734429577084410577660041824943911180177829635866986003184335384892596551680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) + ((q11EdgeS000G036082E2LogUp - q11EdgeS000G036082E2LogDown) / q11EdgeS000G036082E2LogDown)) + ((q11EdgeS000G036082E2LogK : Rat) * L2.lo)) = N3.frac (-28456717606809062625754785033803110378315188877564064813384353346396213634630488230344046319795738721136583306159704575693749254203120446116201795183707813010668831448715783087) (15933910599857179969365560000359140721017621526992363838521085618754062207687097343864224856336315575654760364706510916822450430835329722023313935793389568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (47801731799571539908096680001077422163052864580977091515563256856262186623061292031592674569008946726964281094119532750467351292505989166069941807380168704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1963641740719 : Int) * 47801731799571539908096680001077422163052864580977091515563256856262186623061292031592674569008946726964281094119532750467351292505989166069941807380168704000000000000000000000 ≤ (-85370152956139563442291590285726765964656665784956367592813467748522601290810484590510651335104421332196673042267076460803879020714328969316868167114732514894243385712372530419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2325310038293724765278666774511770823056012371848889274228551980437131106112380130961291722776127718569876035513469233146438453393625588310334120242548659467857736097234681856 rfl
  have hInt115 : (-85370152956139563442291590285726765964656665784956367592813467748522601290810484590510651335104421332196673042267076460803879020714328969316868167114732514894243385712372530419 : Int) * 1099511627776 < ((-1963641740719 : Int)+1) * 47801731799571539908096680001077422163052864580977091515563256856262186623061292031592674569008946726964281094119532750467351292505989166069941807380168704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45476421761277815142818013226565651339996852209128202241334704875825055516948911900631382846232819008394405058606063517320912839112363577759607687137620044532142263902765318143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) + ((q11EdgeS000G036082E2LogK : Rat) * L2.hi))) = N3.frac (-1963641740719) 1099511627776 := root129_rdn_cert (-1963641740719 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15933910599857179969365560000359140721017621526992363838521085618754062207687097343864224856336315575654760364706510916822450430835329722023313935793389568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1963641737597 : Int)-1) * 15933910599857179969365560000359140721017621526992363838521085618754062207687097343864224856336315575654760364706510916822450430835329722023313935793389568000000000000000000000 < (-28456717606809062625754785033803110378315188877564064813384353346396213634630488230344046319795738721136583306159704575693749254203120446116201795183707813010668831448715783087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10151776808820255625727513508108398885060118063569631546302052468062342567324995096669704142708021333908744572882965904451602513302172078647763591117059543354729073230099775487 rfl
  have hInt119 : (-28456717606809062625754785033803110378315188877564064813384353346396213634630488230344046319795738721136583306159704575693749254203120446116201795183707813010668831448715783087 : Int) * 1099511627776 ≤ (-1963641737597 : Int) * 15933910599857179969365560000359140721017621526992363838521085618754062207687097343864224856336315575654760364706510916822450430835329722023313935793389568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5782133791036924343638046492250741835957503463422732292219033150691719640362102247194520713628294241746015791823545012370847917533157643375550344676330024645270926769900224512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) + ((q11EdgeS000G036082E2LogUp - q11EdgeS000G036082E2LogDown) / q11EdgeS000G036082E2LogDown)) + ((q11EdgeS000G036082E2LogK : Rat) * L2.lo))) = N3.frac (-1963641737597) 1099511627776 := root129_rup_cert (-1963641737597 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082E2LogPositive.lo = N3.frac (-1963641740719) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G036082E2LogPositive.hi = N3.frac (-1963641737597) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1963641740719 : Int) * 1099511627776 = (-1963641740719 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) + ((q11EdgeS000G036082E2LogK : Rat) * L2.hi))) = q11EdgeS000G036082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1963641737597 : Int) * 1099511627776 = (-1963641737597 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082E2LogY * q11EdgeS000G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082E2LogY) * q11EdgeS000G036082E2LogP6) / ((1 : Rat) - (q11EdgeS000G036082E2LogY ^ 2))))) + ((q11EdgeS000G036082E2LogUp - q11EdgeS000G036082E2LogDown) / q11EdgeS000G036082E2LogDown)) + ((q11EdgeS000G036082E2LogK : Rat) * L2.lo))) = q11EdgeS000G036082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082E2LogValue : QI := ⟨((-1963641740719 : Rat) / 1099511627776), ((-1963641737597 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082E2LogValue_exact : logI q11EdgeS000G036082E2LogArgument = q11EdgeS000G036082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082E2LogArgument q11EdgeS000G036082E2LogK q11EdgeS000G036082E2LogPositive q11EdgeS000G036082E2LogValue q11EdgeS000G036082E2LogK_exact q11EdgeS000G036082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E2LogArgument = N3.frac (6716219068660018166769712258959882800401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (6716219068660018166769712258959882800401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6716219068660018166769712258959882800400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082E2LogPositive.lo = N3.frac (-1963641740719) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082E2LogPositive.hi = N3.frac (-1963641737597) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082E2LogValue.lo = N3.frac (-1963641740719) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082E2LogValue.hi = N3.frac (-1963641737597) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1963641740719 : Int) * 1099511627776 = (-1963641740719 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082E2LogPositive.lo = q11EdgeS000G036082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1963641737597 : Int) * 1099511627776 = (-1963641737597 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082E2LogPositive.hi = q11EdgeS000G036082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082E2AtanMagnitude : Rat := ((80942789274665380201 : Rat) / 12825128970000000000)
def q11EdgeS000G036082E2AtanReduced : Rat := ((12825128970000000000 : Rat) / 80942789274665380201)
def q11EdgeS000G036082E2AtanRatio : Rat := ((-29642273394665380201 : Rat) / 336596286068661520804)
def q11EdgeS000G036082E2AtanDown : Rat := ((-12103529369 : Rat) / 137438953472)
def q11EdgeS000G036082E2AtanUp : Rat := ((-96828234951 : Rat) / 1099511627776)
def q11EdgeS000G036082E2AtanIndex : Nat := 1
theorem q11EdgeS000G036082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082E2AtanArgument = q11EdgeS000G036082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082E2AtanArgument = N3.frac (80942789274665380201) (12825128970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (0 : Int) * 12825128970000000000 ≤ (80942789274665380201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80942789274665380201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082E2AtanMagnitude = N3.frac (80942789274665380201) (12825128970000000000) := rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80942789274665380201 : Int) * 12825128970000000000 = (80942789274665380201 : Int) * 12825128970000000000 := rfl
  have hBridge11 : q11EdgeS000G036082E2AtanArgument = q11EdgeS000G036082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082E2AtanMagnitude = q11EdgeS000G036082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G036082E2AtanMagnitude = N3.frac (80942789274665380201) (12825128970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (1 : Int) * 12825128970000000000 < (80942789274665380201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68117660304665380200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12825128970000000000 * (80942789274665380201 : Int) = (12825128970000000000 : Int) * 1 * (80942789274665380201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082E2AtanMagnitude) = N3.frac (12825128970000000000) (80942789274665380201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082E2AtanReduced = N3.frac (12825128970000000000) (80942789274665380201) := rfl
  have hInt14 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12825128970000000000 : Int) * 80942789274665380201 = (12825128970000000000 : Int) * 80942789274665380201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082E2AtanMagnitude) = q11EdgeS000G036082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082E2AtanIndex_exact : atIdx q11EdgeS000G036082E2AtanReduced = q11EdgeS000G036082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G036082E2AtanReduced = N3.frac (12825128970000000000) (80942789274665380201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (80942789274665380201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80942789274665380200 rfl
  have hInt12 : (1 : Int) * 80942789274665380201 ≤ (12825128970000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21658242485334619799 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G036082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (80942789274665380201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80942789274665380200 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (12825128970000000000 : Int) * 8 < (3 : Int) * 80942789274665380201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140227336063996140602 rfl
  have hBridge25 : q11EdgeS000G036082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G036082E2AtanIndex]
theorem q11EdgeS000G036082E2AtanRatio_exact : (q11EdgeS000G036082E2AtanReduced - (q11EdgeS000G036082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082E2AtanReduced * ((q11EdgeS000G036082E2AtanIndex : Rat) / 4)) = q11EdgeS000G036082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G036082E2AtanReduced = N3.frac (12825128970000000000) (80942789274665380201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G036082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G036082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G036082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (323771157098661520804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12825128970000000000 : Int) * 4 - (1 : Int) * 80942789274665380201) * (323771157098661520804 : Int) = (-29642273394665380201 : Int) * 80942789274665380201 * 4 := rfl
  have hBridge16 : (q11EdgeS000G036082E2AtanReduced - ((q11EdgeS000G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-29642273394665380201) (323771157098661520804) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825128970000000000 : Int) * (1 : Int) * (80942789274665380201 : Int) = (3206282242500000000 : Int) * 80942789274665380201 * 4 := rfl
  have hBridge22 : (q11EdgeS000G036082E2AtanReduced * ((q11EdgeS000G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (3206282242500000000) (80942789274665380201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 80942789274665380201 + (3206282242500000000 : Int) * 1) * (80942789274665380201 : Int) = (84149071517165380201 : Int) * 1 * 80942789274665380201 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082E2AtanReduced * ((q11EdgeS000G036082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (84149071517165380201) (80942789274665380201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (323771157098661520804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80942789274665380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336596286068661520804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84149071517165380201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-29642273394665380201 : Int) * 80942789274665380201 * (336596286068661520804 : Int) = (-29642273394665380201 : Int) * 323771157098661520804 * (84149071517165380201 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082E2AtanReduced - ((q11EdgeS000G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082E2AtanReduced * ((q11EdgeS000G036082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-29642273394665380201) (336596286068661520804) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082E2AtanRatio = N3.frac (-29642273394665380201) (336596286068661520804) := rfl
  have hInt35 : (336596286068661520804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (336596286068661520804 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-29642273394665380201 : Int) * 336596286068661520804 = (-29642273394665380201 : Int) * 336596286068661520804 := rfl
  have hBridge38 : ((q11EdgeS000G036082E2AtanReduced - ((q11EdgeS000G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082E2AtanReduced * ((q11EdgeS000G036082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082E2AtanDown_exact : rdn q11EdgeS000G036082E2AtanRatio = q11EdgeS000G036082E2AtanDown := by
  have hBridge1 : q11EdgeS000G036082E2AtanRatio = N3.frac (-29642273394665380201) (336596286068661520804) := rfl
  have hInt2 : 0 < (336596286068661520804 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96828234952 : Int) * 336596286068661520804 ≤ (-29642273394665380201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277212680935915878432 rfl
  have hInt4 : (-29642273394665380201 : Int) * 1099511627776 < ((-96828234952 : Int)+1) * 336596286068661520804 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59383605132745642371 rfl
  have hBridge5 : (rdn q11EdgeS000G036082E2AtanRatio) = N3.frac (-96828234952) 1099511627776 := root129_rdn_cert (-96828234952 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96828234952 : Int) * 137438953472 = (-12103529369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082E2AtanRatio) = q11EdgeS000G036082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082E2AtanUp_exact : rup q11EdgeS000G036082E2AtanRatio = q11EdgeS000G036082E2AtanUp := by
  have hBridge1 : q11EdgeS000G036082E2AtanRatio = N3.frac (-29642273394665380201) (336596286068661520804) := rfl
  have hInt2 : 0 < (336596286068661520804 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96828234951 : Int)-1) * 336596286068661520804 < (-29642273394665380201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277212680935915878431 rfl
  have hInt4 : (-29642273394665380201 : Int) * 1099511627776 ≤ (-96828234951 : Int) * 336596286068661520804 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59383605132745642372 rfl
  have hBridge5 : (rup q11EdgeS000G036082E2AtanRatio) = N3.frac (-96828234951) 1099511627776 := root129_rup_cert (-96828234951 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082E2AtanUp = N3.frac (-96828234951) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96828234951 : Int) * 1099511627776 = (-96828234951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082E2AtanRatio) = q11EdgeS000G036082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082E2AtanH0 : Rat := ((8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G036082E2AtanH1 : Rat := ((146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G036082E2AtanH2 : Rat := ((4645091542741318874898706135774697018815641807826574398521056496897877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G036082E2AtanH3 : Rat := ((35112656468225074207840261794236593692131738719 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G036082E2AtanH4 : Rat := ((206465666437588179559175 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G036082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082E2AtanP1 : Rat := ((146495423186245538161 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G036082E2AtanP2 : Rat := ((21460909014517166824204074690880507261921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G036082E2AtanP3 : Rat := ((3143924948043204043506348456911037325081768481524145227667281 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G036082E2AtanP4 : Rat := ((460570615729384192514873421342150812084030249599559214011621846797275616496610241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G036082E2AtanP5 : Rat := ((67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G036082E2AtanP6 : Rat := ((9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G036082E2AtanH6_exact : hsum (-q11EdgeS000G036082E2AtanDown ^ 2) 6 0 = q11EdgeS000G036082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge8 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (-146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082E2AtanH5_exact : hsum (-q11EdgeS000G036082E2AtanDown ^ 2) 5 1 = q11EdgeS000G036082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge8 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (-146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-146495423186245538161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH6)) = q11EdgeS000G036082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E2AtanDown ^ 2) 5 0 q11EdgeS000G036082E2AtanH6 q11EdgeS000G036082E2AtanH5 q11EdgeS000G036082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2dadb0b107642468 : q11EdgeS000G036082E2AtanH4 = N3.frac (206465666437588179559175) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanH4_exact : hsum (-q11EdgeS000G036082E2AtanDown ^ 2) 4 2 = q11EdgeS000G036082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge8 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (-146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E2AtanH4 = N3.frac (206465666437588179559175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2dadb0b107642468
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-146495423186245538161 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-146495423186245538161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH5) = N3.frac (-146495423186245538161) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-146495423186245538161 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206465666437588179559175 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH5)) = N3.frac (206465666437588179559175) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206465666437588179559175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206465666437588179559175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH5)) = q11EdgeS000G036082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E2AtanDown ^ 2) 4 1 q11EdgeS000G036082E2AtanH5 q11EdgeS000G036082E2AtanH4 q11EdgeS000G036082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f825591eaa6d0cb : q11EdgeS000G036082E2AtanH3 = N3.frac (35112656468225074207840261794236593692131738719) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanH3_exact : hsum (-q11EdgeS000G036082E2AtanDown ^ 2) 3 3 = q11EdgeS000G036082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge8 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (-146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E2AtanH3 = N3.frac (35112656468225074207840261794236593692131738719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5f825591eaa6d0cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E2AtanH4 = N3.frac (206465666437588179559175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2dadb0b107642468
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-146495423186245538161 : Int) * (206465666437588179559175 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-30246275178204692621759421376915847620177175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH4) = N3.frac (-30246275178204692621759421376915847620177175) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-30246275178204692621759421376915847620177175 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35112656468225074207840261794236593692131738719 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH4)) = N3.frac (35112656468225074207840261794236593692131738719) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35112656468225074207840261794236593692131738719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35112656468225074207840261794236593692131738719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH4)) = q11EdgeS000G036082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E2AtanDown ^ 2) 3 2 q11EdgeS000G036082E2AtanH4 q11EdgeS000G036082E2AtanH3 q11EdgeS000G036082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1993031856725000 : q11EdgeS000G036082E2AtanH2 = N3.frac (4645091542741318874898706135774697018815641807826574398521056496897877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanH2_exact : hsum (-q11EdgeS000G036082E2AtanDown ^ 2) 2 4 = q11EdgeS000G036082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge8 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (-146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E2AtanH2 = N3.frac (4645091542741318874898706135774697018815641807826574398521056496897877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1993031856725000
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E2AtanH3 = N3.frac (35112656468225074207840261794236593692131738719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5f825591eaa6d0cb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-146495423186245538161 : Int) * (35112656468225074207840261794236593692131738719 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5143843468505893905470845610290799078398692675715956766028795755759 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH3) = N3.frac (-5143843468505893905470845610290799078398692675715956766028795755759) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5143843468505893905470845610290799078398692675715956766028795755759 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4645091542741318874898706135774697018815641807826574398521056496897877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH3)) = N3.frac (4645091542741318874898706135774697018815641807826574398521056496897877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4645091542741318874898706135774697018815641807826574398521056496897877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4645091542741318874898706135774697018815641807826574398521056496897877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH3)) = q11EdgeS000G036082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E2AtanDown ^ 2) 2 3 q11EdgeS000G036082E2AtanH3 q11EdgeS000G036082E2AtanH2 q11EdgeS000G036082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0d2b1b47d376ff5 : q11EdgeS000G036082E2AtanH1 = N3.frac (146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanH1_exact : hsum (-q11EdgeS000G036082E2AtanDown ^ 2) 1 5 = q11EdgeS000G036082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge8 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (-146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E2AtanH1 = N3.frac (146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e0d2b1b47d376ff5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E2AtanH2 = N3.frac (4645091542741318874898706135774697018815641807826574398521056496897877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1993031856725000
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-146495423186245538161 : Int) * (4645091542741318874898706135774697018815641807826574398521056496897877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-680484651292739662341136704579426231088187586570080278495584036529611728672001528923384197 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH2) = N3.frac (-680484651292739662341136704579426231088187586570080278495584036529611728672001528923384197) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-680484651292739662341136704579426231088187586570080278495584036529611728672001528923384197 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH2)) = N3.frac (146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH2)) = q11EdgeS000G036082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E2AtanDown ^ 2) 1 4 q11EdgeS000G036082E2AtanH2 q11EdgeS000G036082E2AtanH1 q11EdgeS000G036082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb33e937b520e52a : q11EdgeS000G036082E2AtanH0 = N3.frac (8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanH0_exact : hsum (-q11EdgeS000G036082E2AtanDown ^ 2) 0 6 = q11EdgeS000G036082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge8 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (-146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082E2AtanH0 = N3.frac (8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bb33e937b520e52a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082E2AtanH1 = N3.frac (146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e0d2b1b47d376ff5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-146495423186245538161 : Int) * (146368049890352974690162286427472559769814687081189692814300804651239788347993866948690613883 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-21442249409632758867948504902256238732482638204960894070749045464949468267675319036782005671506071865928792889163 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH1) = N3.frac (-21442249409632758867948504902256238732482638204960894070749045464949468267675319036782005671506071865928792889163) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-21442249409632758867948504902256238732482638204960894070749045464949468267675319036782005671506071865928792889163 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH1)) = N3.frac (8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082E2AtanDown ^ 2)) * q11EdgeS000G036082E2AtanH1)) = q11EdgeS000G036082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082E2AtanDown ^ 2) 0 5 q11EdgeS000G036082E2AtanH1 q11EdgeS000G036082E2AtanH0 q11EdgeS000G036082E2AtanH1_exact hBridge33
theorem q11EdgeS000G036082E2AtanP0_exact : (q11EdgeS000G036082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5291678dfda7ca10 : q11EdgeS000G036082E2AtanP1 = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanP1_exact : (q11EdgeS000G036082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G036082E2AtanP1 = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5291678dfda7ca10
  have hBridge2 : q11EdgeS000G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge10 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (146495423186245538161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E2AtanP0 * (q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146495423186245538161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (146495423186245538161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E2AtanP0 * (q11EdgeS000G036082E2AtanDown ^ 2)) = q11EdgeS000G036082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2AtanDown ^ 2) 0 q11EdgeS000G036082E2AtanP0 q11EdgeS000G036082E2AtanP1 q11EdgeS000G036082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7e793a7e7c774f2 : q11EdgeS000G036082E2AtanP2 = N3.frac (21460909014517166824204074690880507261921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanP2_exact : (q11EdgeS000G036082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G036082E2AtanP2 = N3.frac (21460909014517166824204074690880507261921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f7e793a7e7c774f2
  have hBridge2 : q11EdgeS000G036082E2AtanP1 = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5291678dfda7ca10
  have hBridge3 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge10 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146495423186245538161 : Int) * (146495423186245538161 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (21460909014517166824204074690880507261921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E2AtanP1 * (q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (21460909014517166824204074690880507261921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21460909014517166824204074690880507261921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (21460909014517166824204074690880507261921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E2AtanP1 * (q11EdgeS000G036082E2AtanDown ^ 2)) = q11EdgeS000G036082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2AtanDown ^ 2) 1 q11EdgeS000G036082E2AtanP1 q11EdgeS000G036082E2AtanP2 q11EdgeS000G036082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3d4f2a6b7efa5d63 : q11EdgeS000G036082E2AtanP3 = N3.frac (3143924948043204043506348456911037325081768481524145227667281) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanP3_exact : (q11EdgeS000G036082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G036082E2AtanP3 = N3.frac (3143924948043204043506348456911037325081768481524145227667281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3d4f2a6b7efa5d63
  have hBridge2 : q11EdgeS000G036082E2AtanP2 = N3.frac (21460909014517166824204074690880507261921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f7e793a7e7c774f2
  have hBridge3 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge10 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21460909014517166824204074690880507261921 : Int) * (146495423186245538161 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3143924948043204043506348456911037325081768481524145227667281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E2AtanP2 * (q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (3143924948043204043506348456911037325081768481524145227667281) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3143924948043204043506348456911037325081768481524145227667281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3143924948043204043506348456911037325081768481524145227667281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E2AtanP2 * (q11EdgeS000G036082E2AtanDown ^ 2)) = q11EdgeS000G036082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2AtanDown ^ 2) 2 q11EdgeS000G036082E2AtanP2 q11EdgeS000G036082E2AtanP3 q11EdgeS000G036082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be10bdb07ba1a82a : q11EdgeS000G036082E2AtanP4 = N3.frac (460570615729384192514873421342150812084030249599559214011621846797275616496610241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanP4_exact : (q11EdgeS000G036082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G036082E2AtanP4 = N3.frac (460570615729384192514873421342150812084030249599559214011621846797275616496610241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_be10bdb07ba1a82a
  have hBridge2 : q11EdgeS000G036082E2AtanP3 = N3.frac (3143924948043204043506348456911037325081768481524145227667281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3d4f2a6b7efa5d63
  have hBridge3 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge10 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3143924948043204043506348456911037325081768481524145227667281 : Int) * (146495423186245538161 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (460570615729384192514873421342150812084030249599559214011621846797275616496610241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E2AtanP3 * (q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (460570615729384192514873421342150812084030249599559214011621846797275616496610241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (460570615729384192514873421342150812084030249599559214011621846797275616496610241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (460570615729384192514873421342150812084030249599559214011621846797275616496610241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E2AtanP3 * (q11EdgeS000G036082E2AtanDown ^ 2)) = q11EdgeS000G036082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2AtanDown ^ 2) 3 q11EdgeS000G036082E2AtanP3 q11EdgeS000G036082E2AtanP4 q11EdgeS000G036082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4c38fd0d4967abbf : q11EdgeS000G036082E2AtanP5 = N3.frac (67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanP5_exact : (q11EdgeS000G036082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G036082E2AtanP5 = N3.frac (67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4c38fd0d4967abbf
  have hBridge2 : q11EdgeS000G036082E2AtanP4 = N3.frac (460570615729384192514873421342150812084030249599559214011621846797275616496610241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_be10bdb07ba1a82a
  have hBridge3 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge10 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (460570615729384192514873421342150812084030249599559214011621846797275616496610241 : Int) * (146495423186245538161 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E2AtanP4 * (q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E2AtanP4 * (q11EdgeS000G036082E2AtanDown ^ 2)) = q11EdgeS000G036082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2AtanDown ^ 2) 4 q11EdgeS000G036082E2AtanP4 q11EdgeS000G036082E2AtanP5 q11EdgeS000G036082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3de3dd28f82caca9 : q11EdgeS000G036082E2AtanP6 = N3.frac (9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanP6_exact : (q11EdgeS000G036082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G036082E2AtanP6 = N3.frac (9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3de3dd28f82caca9
  have hBridge2 : q11EdgeS000G036082E2AtanP5 = N3.frac (67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4c38fd0d4967abbf
  have hBridge3 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12103529369 : Int) * (-12103529369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (146495423186245538161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082E2AtanDown ^ 2) = (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanDown) := pow_two q11EdgeS000G036082E2AtanDown
  have hBridge10 : (q11EdgeS000G036082E2AtanDown ^ 2) = N3.frac (146495423186245538161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67471487258425812999642106127034639300707703869696403460653129924588769251439986784481166767308906801 : Int) * (146495423186245538161 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082E2AtanP5 * (q11EdgeS000G036082E2AtanDown ^ 2)) = N3.frac (9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082E2AtanP5 * (q11EdgeS000G036082E2AtanDown ^ 2)) = q11EdgeS000G036082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082E2AtanDown ^ 2) 5 q11EdgeS000G036082E2AtanP5 q11EdgeS000G036082E2AtanP6 q11EdgeS000G036082E2AtanP5_exact hBridge19
def q11EdgeS000G036082E2AtanSeries : QI := ⟨((-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641 : Rat) / (45045 * 2 ^ 481)), ((-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G036082E2AtanShifted : QI := ⟨((4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS000G036082E2AtanPositive : QI := ⟨((37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279 : Rat) / (4295825958251953125 * 2 ^ 481)), ((37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS000G036082E2AtanValue : QI := ⟨((1554331016823 : Rat) / 1099511627776), ((1554331016825 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e83a737e7b7d0675 : q11EdgeS000G036082E2AtanSeries.lo = N3.frac (-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_428157110c55da6b : q11EdgeS000G036082E2AtanSeries.hi = N3.frac (-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanSeries_exact : atser q11EdgeS000G036082E2AtanRatio = q11EdgeS000G036082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082E2AtanRatio q11EdgeS000G036082E2AtanDown q11EdgeS000G036082E2AtanUp q11EdgeS000G036082E2AtanH0 q11EdgeS000G036082E2AtanP6 q11EdgeS000G036082E2AtanSeries
    q11EdgeS000G036082E2AtanDown_exact q11EdgeS000G036082E2AtanUp_exact q11EdgeS000G036082E2AtanH0_exact q11EdgeS000G036082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E2AtanDown = N3.frac (-12103529369) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G036082E2AtanUp = N3.frac (-96828234951) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082E2AtanH0 = N3.frac (8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bb33e937b520e52a
  have hBridge7 : q11EdgeS000G036082E2AtanP6 = N3.frac (9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3de3dd28f82caca9
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12103529369 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12103529368 rfl
  have hBridge11 : q11EdgeS000G036082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12103529369 : Int) * (8311562601085171347000390969401797828320819154529583338378032488086773306282973775723376232437394849483861611554997 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-100599242044516402668816522152637040376481454590986561315391581043994403333041205319124703449142579014577253506987575948206893 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanH0) = N3.frac (-100599242044516402668816522152637040376481454590986561315391581043994403333041205319124703449142579014577253506987575948206893) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G036082E2AtanDown) = N3.frac (12103529369) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12103529369) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12103529369 : Int) * (9884264078928463244470039209503124976034641105398738521917273006792114823893182898958067823980883701226707831880837932961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (119634480570262388929480146412802617044712699780568256155577364026099298248611402136427533407046548372370879570352036429922716631609 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G036082E2AtanDown) * q11EdgeS000G036082E2AtanP6) = N3.frac (119634480570262388929480146412802617044712699780568256155577364026099298248611402136427533407046548372370879570352036429922716631609) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (119634480570262388929480146412802617044712699780568256155577364026099298248611402136427533407046548372370879570352036429922716631609 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (119634480570262388929480146412802617044712699780568256155577364026099298248611402136427533407046548372370879570352036429922716631609 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G036082E2AtanDown) * q11EdgeS000G036082E2AtanP6) / (13 : Rat)) = N3.frac (119634480570262388929480146412802617044712699780568256155577364026099298248611402136427533407046548372370879570352036429922716631609) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-100599242044516402668816522152637040376481454590986561315391581043994403333041205319124703449142579014577253506987575948206893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (119634480570262388929480146412802617044712699780568256155577364026099298248611402136427533407046548372370879570352036429922716631609 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanH0) - (((-q11EdgeS000G036082E2AtanDown) * q11EdgeS000G036082E2AtanP6) / (13 : Rat))) = N3.frac (-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-100599242044516402668816522152637040376481454590986561315391581043994403333041205319124703449142579014577253506987575948206893 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (119634480570262388929480146412802617044712699780568256155577364026099298248611402136427533407046548372370879570352036429922716631609 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24703457419321568649335290500619195729730636075418867940102588324714571038849917278902641395286301990574023347028113207920470651995073960919142214271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanH0) + (((-q11EdgeS000G036082E2AtanDown) * q11EdgeS000G036082E2AtanP6) / (13 : Rat))) = N3.frac (-24703457419321568649335290500619195729730636075418867940102588324714571038849917278902641395286301990574023347028113207920470651995073960919142214271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-96828234951 : Int) * 137438953472 - (-12103529369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS000G036082E2AtanUp - q11EdgeS000G036082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-24703457419321568649335290500619195729730636075418867940102588324714571038849917278902641395286301990574023347028113207920470651995073960919142214271 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanH0) + (((-q11EdgeS000G036082E2AtanDown) * q11EdgeS000G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G036082E2AtanUp - q11EdgeS000G036082E2AtanDown)) = N3.frac (-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G036082E2AtanSeries.lo = N3.frac (-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e83a737e7b7d0675
  have hBridge53 : q11EdgeS000G036082E2AtanSeries.hi = N3.frac (-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_428157110c55da6b
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanH0) - (((-q11EdgeS000G036082E2AtanDown) * q11EdgeS000G036082E2AtanP6) / (13 : Rat))) = q11EdgeS000G036082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G036082E2AtanDown * q11EdgeS000G036082E2AtanH0) + (((-q11EdgeS000G036082E2AtanDown) * q11EdgeS000G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G036082E2AtanUp - q11EdgeS000G036082E2AtanDown)) = q11EdgeS000G036082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a7261c3e2be64a6b : q11EdgeS000G036082E2AtanShifted.lo = N3.frac (4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_652ce05587cb0235 : q11EdgeS000G036082E2AtanShifted.hi = N3.frac (4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanShifted_exact : atanS q11EdgeS000G036082E2AtanReduced = q11EdgeS000G036082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082E2AtanReduced q11EdgeS000G036082E2AtanRatio q11EdgeS000G036082E2AtanIndex q11EdgeS000G036082E2AtanSeries q11EdgeS000G036082E2AtanShifted
    q11EdgeS000G036082E2AtanIndex_exact q11EdgeS000G036082E2AtanRatio_exact q11EdgeS000G036082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G036082E2AtanSeries.lo = N3.frac (-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e83a737e7b7d0675
  have hBridge9 : q11EdgeS000G036082E2AtanSeries.hi = N3.frac (-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_428157110c55da6b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-24703457419322397716285642418974477027145276797554987799112067662729729189982618147039504272303107433380534179608333738115893191607533325345399264641 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G036082E2AtanSeries.lo) = N3.frac (4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-24703457419065783881086106028862990331868798854716057197195086433891291929302324335675547571409518585266199286007140178344265495862135944275697314431 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G036082E2AtanSeries.hi) = N3.frac (4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G036082E2AtanShifted.lo = N3.frac (4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a7261c3e2be64a6b
  have hBridge21 : q11EdgeS000G036082E2AtanShifted.hi = N3.frac (4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_652ce05587cb0235
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G036082E2AtanSeries.lo) = q11EdgeS000G036082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G036082E2AtanSeries.hi) = q11EdgeS000G036082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G036082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ad4e17fe9e7a981f : q11EdgeS000G036082E2AtanPositive.lo = N3.frac (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_654d3273828f1a3f : q11EdgeS000G036082E2AtanPositive.hi = N3.frac (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082E2AtanPositive_exact : atanP q11EdgeS000G036082E2AtanMagnitude = q11EdgeS000G036082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082E2AtanMagnitude q11EdgeS000G036082E2AtanReduced q11EdgeS000G036082E2AtanShifted q11EdgeS000G036082E2AtanPositive
    q11EdgeS000G036082E2AtanReduced_exact q11EdgeS000G036082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E2AtanMagnitude = N3.frac (80942789274665380201) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (1 : Int) * 12825128970000000000 < (80942789274665380201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68117660304665380200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082E2AtanShifted.lo = N3.frac (4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a7261c3e2be64a6b
  have hBridge24 : q11EdgeS000G036082E2AtanShifted.hi = N3.frac (4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_652ce05587cb0235
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4214661781733928010476171202266698857961848580117856046122768631542591765958109790273614578714296255669611293981117704020865794063338335505129055943151177552901041 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082E2AtanShifted.hi) = N3.frac (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4214661781709455408036098852345718196996232913565973940592338444108985450093346843920726835642345894651658217880656359956610526710771385052038029020172379330694223 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082E2AtanShifted.lo) = N3.frac (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082E2AtanPositive.lo = N3.frac (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad4e17fe9e7a981f
  have hBridge46 : q11EdgeS000G036082E2AtanPositive.hi = N3.frac (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_654d3273828f1a3f
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082E2AtanShifted.hi) = q11EdgeS000G036082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082E2AtanShifted.lo) = q11EdgeS000G036082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082E2AtanValue_exact : atanI q11EdgeS000G036082E2AtanArgument = q11EdgeS000G036082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082E2AtanArgument q11EdgeS000G036082E2AtanMagnitude q11EdgeS000G036082E2AtanPositive q11EdgeS000G036082E2AtanValue
    q11EdgeS000G036082E2AtanMagnitude_exact q11EdgeS000G036082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E2AtanArgument = N3.frac (80942789274665380201) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (0 : Int) * 12825128970000000000 ≤ (80942789274665380201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80942789274665380201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082E2AtanPositive.lo = N3.frac (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad4e17fe9e7a981f
  have hBridge10 : q11EdgeS000G036082E2AtanPositive.hi = N3.frac (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_654d3273828f1a3f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1554331016823 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25736239254336971462351607009523674323541149769203632060547393815659258102819664232703118437971910642165369584418933505780174546356125603806338136928423523337109504 rfl
  have hInt13 : (37915630237659048588667138643601432624257752902697061349117462652195178868993887213478363225962652309735637999704825952598752793546777193385733590239598534150835279 : Int) * 1099511627776 < ((1554331016823 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1084737660828714203271876117313708230025897986294038206643677741638423700909649113839085162433781618747411961670956273944986827635562325656445863071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS000G036082E2AtanPositive.lo) = N3.frac (1554331016823) 1099511627776 := root129_rdn_cert (1554331016823 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1554331016825 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25823173431420024682236745929950887160040436833514110044019435983056356199814062648448488292203562752877595713844838956583914355673084738236820679050480458705928191 rfl
  have hInt17 : (37915630237683521191241315878098241713551485984883130367415728078406273536194605517617739378053249237486302093807315757967571968629793592737450424032535772020356017 : Int) * 1099511627776 ≤ (1554331016825 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 997803483745660983386737196886495393526610921983560223171635574241325603915250698093715308202129508035185832245050823141247018318603191225963320949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS000G036082E2AtanPositive.hi) = N3.frac (1554331016825) 1099511627776 := root129_rup_cert (1554331016825 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082E2AtanValue.lo = N3.frac (1554331016823) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082E2AtanValue.hi = N3.frac (1554331016825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1554331016823 : Int) * 1099511627776 = (1554331016823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082E2AtanPositive.lo) = q11EdgeS000G036082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1554331016825 : Int) * 1099511627776 = (1554331016825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082E2AtanPositive.hi) = q11EdgeS000G036082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082E2 : EV := ⟨⟨((-185522477335 : Rat) / 274877906944), ((-185522477177 : Rat) / 274877906944)⟩, ⟨((-1963641740719 : Rat) / 2199023255552), ((-1963641737597 : Rat) / 2199023255552)⟩, ⟨((1554331016823 : Rat) / 1099511627776), ((1554331016825 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082E2AtU_exact : edge q11EdgeS000G036082E2U q11EdgeS000G036082Y = q11EdgeS000G036082E2 := by
  refine q11Edge082_exact q11EdgeS000G036082E2U q11EdgeS000G036082Y q11EdgeS000G036082E2LogArgument q11EdgeS000G036082E2AtanArgument q11EdgeS000G036082E2LogValue q11EdgeS000G036082E2AtanValue q11EdgeS000G036082E2
    q11EdgeS000G036082E2LogArgument_exact q11EdgeS000G036082E2AtanArgument_exact q11EdgeS000G036082E2LogValue_exact q11EdgeS000G036082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082E2U = N3.frac (80942789274665380201) (200156827609215245000) := rfl
  have hBridge5 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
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
  have hInt17 : 0 < (200156827609215245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200156827609215244999 rfl
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (80942789274665380201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80942789274665380201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082E2LogValue.lo = N3.frac (-1963641740719) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082E2LogValue.hi = N3.frac (-1963641737597) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1963641740719 : Int) * (2199023255552 : Int) = (-1963641740719 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.lo) = N3.frac (-1963641740719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1963641737597 : Int) * (2199023255552 : Int) = (-1963641737597 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.hi) = N3.frac (-1963641737597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082E2AtanValue.lo = N3.frac (1554331016823) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082E2AtanValue.hi = N3.frac (1554331016825) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1963641740719 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4162664996271 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4162664996271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80942789274665380201 : Int) * (-4162664996271 : Int) * (440149518670176944895809290240000 : Int) = (-336937715614189303669168462230471 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.lo) - (1 : Rat))) = N3.frac (-336937715614189303669168462230471) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1554331016823 : Int) * (343866811461075738199851008 : Int) = (31147649613790960409859375 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082E2AtanValue.lo) = N3.frac (31147649613790960409859375) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-336937715614189303669168462230471 : Int) * 343866811461075738199851008 + (31147649613790960409859375 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (-297068724108536874344548462230471 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E2AtanValue.lo)) = N3.frac (-297068724108536874344548462230471) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1963641737597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4162664993149 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4162664993149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (80942789274665380201 : Int) * (-4162664993149 : Int) * (440149518670176944895809290240000 : Int) = (-336937715361485915553663145242949 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.hi) - (1 : Rat))) = N3.frac (-336937715361485915553663145242949) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1554331016825 : Int) * (343866811461075738199851008 : Int) = (31147649613831038937890625 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082E2AtanValue.hi) = N3.frac (31147649613831038937890625) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-336937715361485915553663145242949 : Int) * 343866811461075738199851008 + (31147649613831038937890625 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (-297068723855782185713163145242949 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E2AtanValue.hi)) = N3.frac (-297068723855782185713163145242949) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-742089909340 : Int) * 440149518670176944895809290240000 ≤ (-297068724108536874344548462230471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79413191195639161388521964437504 rfl
  have hInt80 : (-297068724108536874344548462230471 : Int) * 1099511627776 < ((-742089909340 : Int)+1) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360736327474537783507287325802495 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E2AtanValue.lo))) = N3.frac (-742089909340) 1099511627776 := root129_rdn_cert (-742089909340 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-742089908708 : Int)-1) * 440149518670176944895809290240000 < (-297068723855782185713163145242949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251786035424498454948918723608575 rfl
  have hInt84 : (-297068723855782185713163145242949 : Int) * 1099511627776 ≤ (-742089908708 : Int) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188363483245678489946890566631424 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E2AtanValue.hi))) = N3.frac (-742089908708) 1099511627776 := root129_rup_cert (-742089908708 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082E2.g.lo = N3.frac (-185522477335) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-742089909340 : Int) * 274877906944 = (-185522477335 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E2AtanValue.lo))) = q11EdgeS000G036082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082E2.g.hi = N3.frac (-185522477177) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-742089908708 : Int) * 274877906944 = (-185522477177 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082E2AtanValue.hi))) = q11EdgeS000G036082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082E2.l.lo = N3.frac (-1963641740719) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1963641740719 : Int) * 2199023255552 = (-1963641740719 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.lo) = q11EdgeS000G036082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082E2.l.hi = N3.frac (-1963641737597) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1963641737597 : Int) * 2199023255552 = (-1963641737597 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082E2LogValue.hi) = q11EdgeS000G036082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082E2.a.lo = N3.frac (1554331016823) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1554331016823 : Int) * 1099511627776 = (1554331016823 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082E2AtanValue.lo = q11EdgeS000G036082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082E2.a.hi = N3.frac (1554331016825) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1554331016825 : Int) * 1099511627776 = (1554331016825 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082E2AtanValue.hi = q11EdgeS000G036082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082E2_exact : edge (q11EdgeS000G036082X - 2) q11EdgeS000G036082Y = q11EdgeS000G036082E2 := by
  rw [q11EdgeS000G036082E2U_exact]
  exact q11EdgeS000G036082E2AtU_exact

end Li2Lean.P0.Q11Data
end
