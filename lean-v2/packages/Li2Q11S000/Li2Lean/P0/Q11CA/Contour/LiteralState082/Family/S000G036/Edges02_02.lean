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
def q11EdgeS000G036082P02U : Rat := ((381178030688488247701 : Rat) / 200156827609215245000)
def q11EdgeS000G036082P02LogArgument : Rat := ((145461175012651221608554485282393531785401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082P02AtanArgument : Rat := ((381178030688488247701 : Rat) / 12825128970000000000)
theorem q11EdgeS000G036082P02U_exact : q11EdgeS000G036082X - pinnedEdge 2 = q11EdgeS000G036082P02U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (16 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (381178030688488247701 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 2) = N3.frac (381178030688488247701) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P02U = N3.frac (381178030688488247701) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (381178030688488247701 : Int) * 200156827609215245000 = (381178030688488247701 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 2) = q11EdgeS000G036082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P02LogArgument_exact : q11EdgeS000G036082P02U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P02LogArgument := by
  have hBridge1 : q11EdgeS000G036082P02U = N3.frac (381178030688488247701) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (381178030688488247701 : Int) * (381178030688488247701 : Int) * (40062755638585110169598444740410025000000 : Int) = (145296691079554088347654485282393531785401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082P02U * q11EdgeS000G036082P02U) = N3.frac (145296691079554088347654485282393531785401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02U ^ 2) = (q11EdgeS000G036082P02U * q11EdgeS000G036082P02U) := pow_two q11EdgeS000G036082P02U
  have hBridge8 : (q11EdgeS000G036082P02U ^ 2) = N3.frac (145296691079554088347654485282393531785401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((145296691079554088347654485282393531785401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (145461175012651221608554485282393531785401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P02U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (145461175012651221608554485282393531785401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P02LogArgument = N3.frac (145461175012651221608554485282393531785401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145461175012651221608554485282393531785401 : Int) * 40062755638585110169598444740410025000000 = (145461175012651221608554485282393531785401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082P02U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P02AtanArgument_exact : q11EdgeS000G036082P02U / q11EdgeS000G036082Y = q11EdgeS000G036082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P02U = N3.frac (381178030688488247701) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (381178030688488247701 : Int) * 40031365521843049 * (12825128970000000000 : Int) = (381178030688488247701 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P02U / q11EdgeS000G036082Y) = N3.frac (381178030688488247701) (12825128970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P02AtanArgument = N3.frac (381178030688488247701) (12825128970000000000) := rfl
  have hInt10 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (381178030688488247701 : Int) * 12825128970000000000 = (381178030688488247701 : Int) * 12825128970000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P02U / q11EdgeS000G036082Y) = q11EdgeS000G036082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P02LogK : Int := 2
def q11EdgeS000G036082P02LogDown : Rat := ((998035773919 : Rat) / 1099511627776)
def q11EdgeS000G036082P02LogUp : Rat := ((31188617935 : Rat) / 34359738368)
def q11EdgeS000G036082P02LogY : Rat := ((-101475853857 : Rat) / 2097547401695)
theorem q11EdgeS000G036082P02LogK_exact : logRed q11EdgeS000G036082P02LogArgument = q11EdgeS000G036082P02LogK := by
  have hBridge1 : q11EdgeS000G036082P02LogArgument = N3.frac (145461175012651221608554485282393531785401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-732924186253755249609782968778617625399 : Int) * 145461175012651221608554485282393531785401 + (2661125317724841161792235322104927206619 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P02LogArgument.num = (145461175012651221608554485282393531785401 : Int) ∧ q11EdgeS000G036082P02LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (-732924186253755249609782968778617625399) (2661125317724841161792235322104927206619) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145461175012651221608554485282393531785401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145461175012651221608554485282393531785401 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145461175012651221608554485282393531785401 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160251022554340440678393778961640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145461175012651221608554485282393531785401 : Int) * 1 * (160251022554340440678393778961640100000000 : Int) = (145461175012651221608554485282393531785401 : Int) * 40062755638585110169598444740410025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P02LogArgument / pow2z (2 : Int)) = N3.frac (145461175012651221608554485282393531785401) (160251022554340440678393778961640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160251022554340440678393778961640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160251022554340440678393778961640099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (145461175012651221608554485282393531785401 : Int) * 3 ≤ (4 : Int) * 160251022554340440678393778961640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204620565179408097887911659999379804643797 rfl
  have hBridge42 : (q11EdgeS000G036082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160251022554340440678393778961640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160251022554340440678393778961640099999999 rfl
  have hInt45 : (2 : Int) * 160251022554340440678393778961640100000000 ≤ (145461175012651221608554485282393531785401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115881479929272783468875897923900395356203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145461175012651221608554485282393531785401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G036082P02LogDown_exact : rdn (q11EdgeS000G036082P02LogArgument / pow2z q11EdgeS000G036082P02LogK) = q11EdgeS000G036082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogArgument = N3.frac (145461175012651221608554485282393531785401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160251022554340440678393778961640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145461175012651221608554485282393531785401 : Int) * 1 * (160251022554340440678393778961640100000000 : Int) = (145461175012651221608554485282393531785401 : Int) * 40062755638585110169598444740410025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P02LogArgument / pow2z q11EdgeS000G036082P02LogK) = N3.frac (145461175012651221608554485282393531785401) (160251022554340440678393778961640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160251022554340440678393778961640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998035773919 : Int) * 160251022554340440678393778961640100000000 ≤ (145461175012651221608554485282393531785401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37476119116402631414849749735297122898176 rfl
  have hInt18 : (145461175012651221608554485282393531785401 : Int) * 1099511627776 < ((998035773919 : Int)+1) * 160251022554340440678393778961640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122774903437937809263544029226342977101823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P02LogArgument / pow2z q11EdgeS000G036082P02LogK)) = N3.frac (998035773919) 1099511627776 := root129_rdn_cert (998035773919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P02LogDown = N3.frac (998035773919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998035773919 : Int) * 1099511627776 = (998035773919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P02LogArgument / pow2z q11EdgeS000G036082P02LogK)) = q11EdgeS000G036082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P02LogUp_exact : rup (q11EdgeS000G036082P02LogArgument / pow2z q11EdgeS000G036082P02LogK) = q11EdgeS000G036082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogArgument = N3.frac (145461175012651221608554485282393531785401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160251022554340440678393778961640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145461175012651221608554485282393531785401 : Int) * 1 * (160251022554340440678393778961640100000000 : Int) = (145461175012651221608554485282393531785401 : Int) * 40062755638585110169598444740410025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P02LogArgument / pow2z q11EdgeS000G036082P02LogK) = N3.frac (145461175012651221608554485282393531785401) (160251022554340440678393778961640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160251022554340440678393778961640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998035773920 : Int)-1) * 160251022554340440678393778961640100000000 < (145461175012651221608554485282393531785401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37476119116402631414849749735297122898175 rfl
  have hInt18 : (145461175012651221608554485282393531785401 : Int) * 1099511627776 ≤ (998035773920 : Int) * 160251022554340440678393778961640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122774903437937809263544029226342977101824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P02LogArgument / pow2z q11EdgeS000G036082P02LogK)) = N3.frac (998035773920) 1099511627776 := root129_rup_cert (998035773920 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P02LogUp = N3.frac (31188617935) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998035773920 : Int) * 34359738368 = (31188617935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P02LogArgument / pow2z q11EdgeS000G036082P02LogK)) = q11EdgeS000G036082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P02LogY_exact : logCoordinate q11EdgeS000G036082P02LogDown = q11EdgeS000G036082P02LogY := by
  have hBridge1 : q11EdgeS000G036082P02LogDown = N3.frac (998035773919) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998035773919 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101475853857 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P02LogDown - (1 : Rat)) = N3.frac (-101475853857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998035773919 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097547401695 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P02LogDown + (1 : Rat)) = N3.frac (2097547401695) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101475853857 : Int) * 1099511627776 * (2097547401695 : Int) = (-101475853857 : Int) * 1099511627776 * (2097547401695 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P02LogDown - (1 : Rat)) / (q11EdgeS000G036082P02LogDown + (1 : Rat))) = N3.frac (-101475853857) (2097547401695) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P02LogDown = ((q11EdgeS000G036082P02LogDown - (1 : Rat)) / (q11EdgeS000G036082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P02LogDown = N3.frac (-101475853857) (2097547401695) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt23 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101475853857 : Int) * 2097547401695 = (-101475853857 : Int) * 2097547401695 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P02LogDown = q11EdgeS000G036082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P02LogH0 : Rat := ((18148874052251966534357637760465299285854766342028969605719789002271035184707127157600412455977086494161972896180544771758724 : Rat) / 18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875)
def q11EdgeS000G036082P02LogH1 : Rat := ((4127598254372658252313612111989100024811187365405642146278213999936124490563569807878580108003453803 : Rat) / 12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625)
def q11EdgeS000G036082P02LogH2 : Rat := ((187680925756380592789288320576485581891707321171121396101958278305777825824 : Rat) / 936835608421105563042792140501801629295405665896571249861629566476430796875)
def q11EdgeS000G036082P02LogH3 : Rat := ((213319809111421267988012041365183423431027152270007 : Rat) / 1490520184053680906755311210669757876898682094098125)
def q11EdgeS000G036082P02LogH4 : Rat := ((48489432266175967573591316 : Rat) / 435570805133387123198429475)
def q11EdgeS000G036082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P02LogP1 : Rat := ((10297348916007221776449 : Rat) / 4399705102357445688873025)
def q11EdgeS000G036082P02LogP2 : Rat := ((106035394697995105359777461112623079331049601 : Rat) / 19357404987710141646172872865841011388294572650625)
def q11EdgeS000G036082P02LogP3 : Rat := ((1091883456651797809466000629708705934406709768690509348682952646849 : Rat) / 85166873492827778458435649136527420845036878717870113623784506043311890625)
def q11EdgeS000G036082P02LogP4 : Rat := ((11243504928759608500988196789000171802039549441999192096543375823694013842276796322259201 : Rat) / 374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625)
def q11EdgeS000G036082P02LogP5 : Rat := ((115778293290284609901333924697460496582343499898675708716543499242056004440288472986317004656595377312255357249 : Rat) / 1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625)
def q11EdgeS000G036082P02LogP6 : Rat := ((1192209482909878426050772948553713077986081403085600632264627443306529736794006023436152605453938117660440920311578806742054909628801 : Rat) / 7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625)
theorem q11EdgeS000G036082P02LogH6_exact : hsum (q11EdgeS000G036082P02LogY ^ 2) 6 0 = q11EdgeS000G036082P02LogH6 := by
  have hBridge1 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt2 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge6 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge8 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P02LogH5_exact : hsum (q11EdgeS000G036082P02LogY ^ 2) 5 1 = q11EdgeS000G036082P02LogH5 := by
  have hBridge1 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt2 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge6 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge8 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10297348916007221776449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4399705102357445688873025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH6)) = q11EdgeS000G036082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 5 0 q11EdgeS000G036082P02LogH6 q11EdgeS000G036082P02LogH5 q11EdgeS000G036082P02LogH6_exact hBridge32
theorem q11EdgeS000G036082P02LogH4_exact : hsum (q11EdgeS000G036082P02LogY ^ 2) 4 2 = q11EdgeS000G036082P02LogH4 := by
  have hBridge1 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt2 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge6 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge8 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogH4 = N3.frac (48489432266175967573591316) (435570805133387123198429475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48396756125931902577603275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10297348916007221776449 : Int) * (1 : Int) * (48396756125931902577603275 : Int) = (10297348916007221776449 : Int) * 4399705102357445688873025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH5) = N3.frac (10297348916007221776449) (48396756125931902577603275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48396756125931902577603275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435570805133387123198429475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48396756125931902577603275 + (10297348916007221776449 : Int) * 9) * (435570805133387123198429475 : Int) = (48489432266175967573591316 : Int) * 9 * 48396756125931902577603275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH5)) = N3.frac (48489432266175967573591316) (435570805133387123198429475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435570805133387123198429475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435570805133387123198429475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48489432266175967573591316 : Int) * 435570805133387123198429475 = (48489432266175967573591316 : Int) * 435570805133387123198429475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH5)) = q11EdgeS000G036082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 4 1 q11EdgeS000G036082P02LogH5 q11EdgeS000G036082P02LogH4 q11EdgeS000G036082P02LogH5_exact hBridge32
theorem q11EdgeS000G036082P02LogH3_exact : hsum (q11EdgeS000G036082P02LogY ^ 2) 3 3 = q11EdgeS000G036082P02LogH3 := by
  have hBridge1 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt2 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge6 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge8 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogH3 = N3.frac (213319809111421267988012041365183423431027152270007) (1490520184053680906755311210669757876898682094098125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P02LogH4 = N3.frac (48489432266175967573591316) (435570805133387123198429475) := rfl
  have hInt19 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435570805133387123198429475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212931454864811558107901601524251125271240299156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10297348916007221776449 : Int) * (48489432266175967573591316 : Int) * (212931454864811558107901601524251125271240299156875 : Int) = (55479178087101411444348548704614022826693301876 : Int) * 4399705102357445688873025 * 435570805133387123198429475 := rfl
  have hBridge23 : ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH4) = N3.frac (55479178087101411444348548704614022826693301876) (212931454864811558107901601524251125271240299156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212931454864811558107901601524251125271240299156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1490520184053680906755311210669757876898682094098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212931454864811558107901601524251125271240299156875 + (55479178087101411444348548704614022826693301876 : Int) * 7) * (1490520184053680906755311210669757876898682094098125 : Int) = (213319809111421267988012041365183423431027152270007 : Int) * 7 * 212931454864811558107901601524251125271240299156875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH4)) = N3.frac (213319809111421267988012041365183423431027152270007) (1490520184053680906755311210669757876898682094098125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1490520184053680906755311210669757876898682094098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1490520184053680906755311210669757876898682094098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213319809111421267988012041365183423431027152270007 : Int) * 1490520184053680906755311210669757876898682094098125 = (213319809111421267988012041365183423431027152270007 : Int) * 1490520184053680906755311210669757876898682094098125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH4)) = q11EdgeS000G036082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 3 2 q11EdgeS000G036082P02LogH4 q11EdgeS000G036082P02LogH3 q11EdgeS000G036082P02LogH4_exact hBridge32
theorem q11EdgeS000G036082P02LogH2_exact : hsum (q11EdgeS000G036082P02LogY ^ 2) 2 4 = q11EdgeS000G036082P02LogH2 := by
  have hBridge1 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt2 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge6 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge8 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogH2 = N3.frac (187680925756380592789288320576485581891707321171121396101958278305777825824) (936835608421105563042792140501801629295405665896571249861629566476430796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P02LogH3 = N3.frac (213319809111421267988012041365183423431027152270007) (1490520184053680906755311210669757876898682094098125) := rfl
  have hInt19 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1490520184053680906755311210669757876898682094098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (936835608421105563042792140501801629295405665896571249861629566476430796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10297348916007221776449 : Int) * (213319809111421267988012041365183423431027152270007 : Int) * (936835608421105563042792140501801629295405665896571249861629566476430796875 : Int) = (313804072159480180729892476125256032626187991807146129632365010491666449 : Int) * 4399705102357445688873025 * 1490520184053680906755311210669757876898682094098125 := rfl
  have hBridge23 : ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH3) = N3.frac (313804072159480180729892476125256032626187991807146129632365010491666449) (936835608421105563042792140501801629295405665896571249861629566476430796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (936835608421105563042792140501801629295405665896571249861629566476430796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (936835608421105563042792140501801629295405665896571249861629566476430796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 936835608421105563042792140501801629295405665896571249861629566476430796875 + (313804072159480180729892476125256032626187991807146129632365010491666449 : Int) * 5) * (936835608421105563042792140501801629295405665896571249861629566476430796875 : Int) = (187680925756380592789288320576485581891707321171121396101958278305777825824 : Int) * 5 * 936835608421105563042792140501801629295405665896571249861629566476430796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH3)) = N3.frac (187680925756380592789288320576485581891707321171121396101958278305777825824) (936835608421105563042792140501801629295405665896571249861629566476430796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (936835608421105563042792140501801629295405665896571249861629566476430796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (936835608421105563042792140501801629295405665896571249861629566476430796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187680925756380592789288320576485581891707321171121396101958278305777825824 : Int) * 936835608421105563042792140501801629295405665896571249861629566476430796875 = (187680925756380592789288320576485581891707321171121396101958278305777825824 : Int) * 936835608421105563042792140501801629295405665896571249861629566476430796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH3)) = q11EdgeS000G036082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 2 3 q11EdgeS000G036082P02LogH3 q11EdgeS000G036082P02LogH2 q11EdgeS000G036082P02LogH3_exact hBridge32
theorem q11EdgeS000G036082P02LogH1_exact : hsum (q11EdgeS000G036082P02LogY ^ 2) 1 5 = q11EdgeS000G036082P02LogH1 := by
  have hBridge1 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt2 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge6 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge8 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogH1 = N3.frac (4127598254372658252313612111989100024811187365405642146278213999936124490563569807878580108003453803) (12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P02LogH2 = N3.frac (187680925756380592789288320576485581891707321171121396101958278305777825824) (936835608421105563042792140501801629295405665896571249861629566476430796875) := rfl
  have hInt19 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (936835608421105563042792140501801629295405665896571249861629566476430796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4121800406440480159612816803635571362881001730489454533223847976377564940361621850496458621441796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10297348916007221776449 : Int) * (187680925756380592789288320576485581891707321171121396101958278305777825824 : Int) * (4121800406440480159612816803635571362881001730489454533223847976377564940361621850496458621441796875 : Int) = (1932615977392697566931769451176220643395211638729204351455341186186516733982652460707162187218976 : Int) * 4399705102357445688873025 * 936835608421105563042792140501801629295405665896571249861629566476430796875 := rfl
  have hBridge23 : ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH2) = N3.frac (1932615977392697566931769451176220643395211638729204351455341186186516733982652460707162187218976) (4121800406440480159612816803635571362881001730489454533223847976377564940361621850496458621441796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4121800406440480159612816803635571362881001730489454533223847976377564940361621850496458621441796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4121800406440480159612816803635571362881001730489454533223847976377564940361621850496458621441796875 + (1932615977392697566931769451176220643395211638729204351455341186186516733982652460707162187218976 : Int) * 3) * (12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625 : Int) = (4127598254372658252313612111989100024811187365405642146278213999936124490563569807878580108003453803 : Int) * 3 * 4121800406440480159612816803635571362881001730489454533223847976377564940361621850496458621441796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH2)) = N3.frac (4127598254372658252313612111989100024811187365405642146278213999936124490563569807878580108003453803) (12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4127598254372658252313612111989100024811187365405642146278213999936124490563569807878580108003453803 : Int) * 12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625 = (4127598254372658252313612111989100024811187365405642146278213999936124490563569807878580108003453803 : Int) * 12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH2)) = q11EdgeS000G036082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 1 4 q11EdgeS000G036082P02LogH2 q11EdgeS000G036082P02LogH1 q11EdgeS000G036082P02LogH2_exact hBridge32
theorem q11EdgeS000G036082P02LogH0_exact : hsum (q11EdgeS000G036082P02LogY ^ 2) 0 6 = q11EdgeS000G036082P02LogH0 := by
  have hBridge1 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt2 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge6 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge8 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P02LogH0 = N3.frac (18148874052251966534357637760465299285854766342028969605719789002271035184707127157600412455977086494161972896180544771758724) (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P02LogH1 = N3.frac (4127598254372658252313612111989100024811187365405642146278213999936124490563569807878580108003453803) (12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625) := rfl
  have hInt19 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10297348916007221776449 : Int) * (4127598254372658252313612111989100024811187365405642146278213999936124490563569807878580108003453803 : Int) * (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 : Int) = (14167773136792531102121463382690504562672512451645523934616364396813996470337449527199703081981477642351222255695054961849 : Int) * 4399705102357445688873025 * 12365401219321440478838450410906714088643005191468363599671543929132694821084865551489375864325390625 := rfl
  have hBridge23 : ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH1) = N3.frac (14167773136792531102121463382690504562672512451645523934616364396813996470337449527199703081981477642351222255695054961849) (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 + (14167773136792531102121463382690504562672512451645523934616364396813996470337449527199703081981477642351222255695054961849 : Int) * 1) * (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 : Int) = (18148874052251966534357637760465299285854766342028969605719789002271035184707127157600412455977086494161972896180544771758724 : Int) * 1 * 18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH1)) = N3.frac (18148874052251966534357637760465299285854766342028969605719789002271035184707127157600412455977086494161972896180544771758724) (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18148874052251966534357637760465299285854766342028969605719789002271035184707127157600412455977086494161972896180544771758724 : Int) * 18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 = (18148874052251966534357637760465299285854766342028969605719789002271035184707127157600412455977086494161972896180544771758724 : Int) * 18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P02LogY ^ 2) * q11EdgeS000G036082P02LogH1)) = q11EdgeS000G036082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 0 5 q11EdgeS000G036082P02LogH1 q11EdgeS000G036082P02LogH0 q11EdgeS000G036082P02LogH1_exact hBridge32
theorem q11EdgeS000G036082P02LogP0_exact : (q11EdgeS000G036082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P02LogP0 := by
  have hBridge1 : q11EdgeS000G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P02LogP1_exact : (q11EdgeS000G036082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P02LogP1 := by
  have hBridge1 : q11EdgeS000G036082P02LogP1 = N3.frac (10297348916007221776449) (4399705102357445688873025) := rfl
  have hBridge2 : q11EdgeS000G036082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt4 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge8 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge10 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10297348916007221776449 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 1 * 4399705102357445688873025 := rfl
  have hBridge15 : (q11EdgeS000G036082P02LogP0 * (q11EdgeS000G036082P02LogY ^ 2)) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10297348916007221776449 : Int) * 4399705102357445688873025 = (10297348916007221776449 : Int) * 4399705102357445688873025 := rfl
  have hBridge19 : (q11EdgeS000G036082P02LogP0 * (q11EdgeS000G036082P02LogY ^ 2)) = q11EdgeS000G036082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 0 q11EdgeS000G036082P02LogP0 q11EdgeS000G036082P02LogP1 q11EdgeS000G036082P02LogP0_exact hBridge19
theorem q11EdgeS000G036082P02LogP2_exact : (q11EdgeS000G036082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P02LogP2 := by
  have hBridge1 : q11EdgeS000G036082P02LogP2 = N3.frac (106035394697995105359777461112623079331049601) (19357404987710141646172872865841011388294572650625) := rfl
  have hBridge2 : q11EdgeS000G036082P02LogP1 = N3.frac (10297348916007221776449) (4399705102357445688873025) := rfl
  have hBridge3 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt4 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge8 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge10 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge9.trans hBridge8
  have hInt11 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19357404987710141646172872865841011388294572650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10297348916007221776449 : Int) * (10297348916007221776449 : Int) * (19357404987710141646172872865841011388294572650625 : Int) = (106035394697995105359777461112623079331049601 : Int) * 4399705102357445688873025 * 4399705102357445688873025 := rfl
  have hBridge15 : (q11EdgeS000G036082P02LogP1 * (q11EdgeS000G036082P02LogY ^ 2)) = N3.frac (106035394697995105359777461112623079331049601) (19357404987710141646172872865841011388294572650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19357404987710141646172872865841011388294572650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19357404987710141646172872865841011388294572650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106035394697995105359777461112623079331049601 : Int) * 19357404987710141646172872865841011388294572650625 = (106035394697995105359777461112623079331049601 : Int) * 19357404987710141646172872865841011388294572650625 := rfl
  have hBridge19 : (q11EdgeS000G036082P02LogP1 * (q11EdgeS000G036082P02LogY ^ 2)) = q11EdgeS000G036082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 1 q11EdgeS000G036082P02LogP1 q11EdgeS000G036082P02LogP2 q11EdgeS000G036082P02LogP1_exact hBridge19
theorem q11EdgeS000G036082P02LogP3_exact : (q11EdgeS000G036082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P02LogP3 := by
  have hBridge1 : q11EdgeS000G036082P02LogP3 = N3.frac (1091883456651797809466000629708705934406709768690509348682952646849) (85166873492827778458435649136527420845036878717870113623784506043311890625) := rfl
  have hBridge2 : q11EdgeS000G036082P02LogP2 = N3.frac (106035394697995105359777461112623079331049601) (19357404987710141646172872865841011388294572650625) := rfl
  have hBridge3 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt4 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge8 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge10 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge9.trans hBridge8
  have hInt11 : (19357404987710141646172872865841011388294572650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85166873492827778458435649136527420845036878717870113623784506043311890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106035394697995105359777461112623079331049601 : Int) * (10297348916007221776449 : Int) * (85166873492827778458435649136527420845036878717870113623784506043311890625 : Int) = (1091883456651797809466000629708705934406709768690509348682952646849 : Int) * 19357404987710141646172872865841011388294572650625 * 4399705102357445688873025 := rfl
  have hBridge15 : (q11EdgeS000G036082P02LogP2 * (q11EdgeS000G036082P02LogY ^ 2)) = N3.frac (1091883456651797809466000629708705934406709768690509348682952646849) (85166873492827778458435649136527420845036878717870113623784506043311890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85166873492827778458435649136527420845036878717870113623784506043311890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85166873492827778458435649136527420845036878717870113623784506043311890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1091883456651797809466000629708705934406709768690509348682952646849 : Int) * 85166873492827778458435649136527420845036878717870113623784506043311890625 = (1091883456651797809466000629708705934406709768690509348682952646849 : Int) * 85166873492827778458435649136527420845036878717870113623784506043311890625 := rfl
  have hBridge19 : (q11EdgeS000G036082P02LogP2 * (q11EdgeS000G036082P02LogY ^ 2)) = q11EdgeS000G036082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 2 q11EdgeS000G036082P02LogP2 q11EdgeS000G036082P02LogP3 q11EdgeS000G036082P02LogP2_exact hBridge19
theorem q11EdgeS000G036082P02LogP4_exact : (q11EdgeS000G036082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P02LogP4 := by
  have hBridge1 : q11EdgeS000G036082P02LogP4 = N3.frac (11243504928759608500988196789000171802039549441999192096543375823694013842276796322259201) (374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625) := rfl
  have hBridge2 : q11EdgeS000G036082P02LogP3 = N3.frac (1091883456651797809466000629708705934406709768690509348682952646849) (85166873492827778458435649136527420845036878717870113623784506043311890625) := rfl
  have hBridge3 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt4 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge8 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge10 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge9.trans hBridge8
  have hInt11 : (85166873492827778458435649136527420845036878717870113623784506043311890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1091883456651797809466000629708705934406709768690509348682952646849 : Int) * (10297348916007221776449 : Int) * (374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625 : Int) = (11243504928759608500988196789000171802039549441999192096543375823694013842276796322259201 : Int) * 85166873492827778458435649136527420845036878717870113623784506043311890625 * 4399705102357445688873025 := rfl
  have hBridge15 : (q11EdgeS000G036082P02LogP3 * (q11EdgeS000G036082P02LogY ^ 2)) = N3.frac (11243504928759608500988196789000171802039549441999192096543375823694013842276796322259201) (374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11243504928759608500988196789000171802039549441999192096543375823694013842276796322259201 : Int) * 374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625 = (11243504928759608500988196789000171802039549441999192096543375823694013842276796322259201 : Int) * 374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625 := rfl
  have hBridge19 : (q11EdgeS000G036082P02LogP3 * (q11EdgeS000G036082P02LogY ^ 2)) = q11EdgeS000G036082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 3 q11EdgeS000G036082P02LogP3 q11EdgeS000G036082P02LogP4 q11EdgeS000G036082P02LogP3_exact hBridge19
theorem q11EdgeS000G036082P02LogP5_exact : (q11EdgeS000G036082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P02LogP5 := by
  have hBridge1 : q11EdgeS000G036082P02LogP5 = N3.frac (115778293290284609901333924697460496582343499898675708716543499242056004440288472986317004656595377312255357249) (1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625) := rfl
  have hBridge2 : q11EdgeS000G036082P02LogP4 = N3.frac (11243504928759608500988196789000171802039549441999192096543375823694013842276796322259201) (374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625) := rfl
  have hBridge3 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt4 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge8 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge10 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge9.trans hBridge8
  have hInt11 : (374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11243504928759608500988196789000171802039549441999192096543375823694013842276796322259201 : Int) * (10297348916007221776449 : Int) * (1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625 : Int) = (115778293290284609901333924697460496582343499898675708716543499242056004440288472986317004656595377312255357249 : Int) * 374709127858225469055710618512324669352818339135404957565804361488869540032874713681496238312890625 * 4399705102357445688873025 := rfl
  have hBridge15 : (q11EdgeS000G036082P02LogP4 * (q11EdgeS000G036082P02LogY ^ 2)) = N3.frac (115778293290284609901333924697460496582343499898675708716543499242056004440288472986317004656595377312255357249) (1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115778293290284609901333924697460496582343499898675708716543499242056004440288472986317004656595377312255357249 : Int) * 1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625 = (115778293290284609901333924697460496582343499898675708716543499242056004440288472986317004656595377312255357249 : Int) * 1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625 := rfl
  have hBridge19 : (q11EdgeS000G036082P02LogP4 * (q11EdgeS000G036082P02LogY ^ 2)) = q11EdgeS000G036082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 4 q11EdgeS000G036082P02LogP4 q11EdgeS000G036082P02LogP5 q11EdgeS000G036082P02LogP4_exact hBridge19
theorem q11EdgeS000G036082P02LogP6_exact : (q11EdgeS000G036082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P02LogP6 := by
  have hBridge1 : q11EdgeS000G036082P02LogP6 = N3.frac (1192209482909878426050772948553713077986081403085600632264627443306529736794006023436152605453938117660440920311578806742054909628801) (7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625) := rfl
  have hBridge2 : q11EdgeS000G036082P02LogP5 = N3.frac (115778293290284609901333924697460496582343499898675708716543499242056004440288472986317004656595377312255357249) (1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625) := rfl
  have hBridge3 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hInt4 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge8 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge10 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge9.trans hBridge8
  have hInt11 : (1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115778293290284609901333924697460496582343499898675708716543499242056004440288472986317004656595377312255357249 : Int) * (10297348916007221776449 : Int) * (7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625 : Int) = (1192209482909878426050772948553713077986081403085600632264627443306529736794006023436152605453938117660440920311578806742054909628801 : Int) * 1648609661737743091205046936098418980117463075416120371071379330715838289839708155279382977535918637865420152174986337890625 * 4399705102357445688873025 := rfl
  have hBridge15 : (q11EdgeS000G036082P02LogP5 * (q11EdgeS000G036082P02LogY ^ 2)) = N3.frac (1192209482909878426050772948553713077986081403085600632264627443306529736794006023436152605453938117660440920311578806742054909628801) (7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1192209482909878426050772948553713077986081403085600632264627443306529736794006023436152605453938117660440920311578806742054909628801 : Int) * 7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625 = (1192209482909878426050772948553713077986081403085600632264627443306529736794006023436152605453938117660440920311578806742054909628801 : Int) * 7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625 := rfl
  have hBridge19 : (q11EdgeS000G036082P02LogP5 * (q11EdgeS000G036082P02LogY ^ 2)) = q11EdgeS000G036082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02LogY ^ 2) 5 q11EdgeS000G036082P02LogP5 q11EdgeS000G036082P02LogP6 q11EdgeS000G036082P02LogP5_exact hBridge19
def q11EdgeS000G036082P02LogPositive : QI := ⟨((708889284585 : Rat) / 549755813888), ((354444642293 : Rat) / 274877906944)⟩
theorem q11EdgeS000G036082P02LogPositive_exact : logPos q11EdgeS000G036082P02LogArgument q11EdgeS000G036082P02LogK = q11EdgeS000G036082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P02LogArgument q11EdgeS000G036082P02LogK q11EdgeS000G036082P02LogDown q11EdgeS000G036082P02LogUp q11EdgeS000G036082P02LogY q11EdgeS000G036082P02LogH0 q11EdgeS000G036082P02LogP6 q11EdgeS000G036082P02LogPositive
    q11EdgeS000G036082P02LogDown_exact q11EdgeS000G036082P02LogUp_exact q11EdgeS000G036082P02LogY_exact q11EdgeS000G036082P02LogH0_exact q11EdgeS000G036082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P02LogDown = N3.frac (998035773919) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082P02LogUp = N3.frac (31188617935) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G036082P02LogY = N3.frac (-101475853857) (2097547401695) := rfl
  have hBridge7 : q11EdgeS000G036082P02LogH0 = N3.frac (18148874052251966534357637760465299285854766342028969605719789002271035184707127157600412455977086494161972896180544771758724) (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875) := rfl
  have hBridge8 : q11EdgeS000G036082P02LogP6 = N3.frac (1192209482909878426050772948553713077986081403085600632264627443306529736794006023436152605453938117660440920311578806742054909628801) (7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998035773919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998035773918 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097547401695 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097547401694 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101475853857 : Int) * 1 < (0 : Int) * 2097547401695 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101475853856 rfl
  have hBridge16 : q11EdgeS000G036082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082P02LogY) = N3.frac (101475853857) (2097547401695) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101475853857) (2097547401695))
  have hInt18 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101475853857 : Int) * (18148874052251966534357637760465299285854766342028969605719789002271035184707127157600412455977086494161972896180544771758724 : Int) * (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 : Int) = (-1841672490995419937781330418752721482651164736650614196570316220087331407507445436790975261185653275222228845299611994745633697488798468 : Int) * 2097547401695 * 18134706279115174003255516297082608781292093829577324081785172637874221188236789708073212752895105016519621673924849716796875 := rfl
  have hBridge22 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0) = N3.frac (-1841672490995419937781330418752721482651164736650614196570316220087331407507445436790975261185653275222228845299611994745633697488798468) (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1841672490995419937781330418752721482651164736650614196570316220087331407507445436790975261185653275222228845299611994745633697488798468 : Int) * (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 : Int) = (-3683344981990839875562660837505442965302329473301228393140632440174662815014890873581950522371306550444457690599223989491267394977596936 : Int) * 1 * 38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) = N3.frac (-3683344981990839875562660837505442965302329473301228393140632440174662815014890873581950522371306550444457690599223989491267394977596936) (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15214342647570685073084881980503990095041302206863243798750174006332242907584321057974282610501054573921540890581754269908140610695372072922555896449730224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101475853857 : Int) * (1192209482909878426050772948553713077986081403085600632264627443306529736794006023436152605453938117660440920311578806742054909628801 : Int) * (15214342647570685073084881980503990095041302206863243798750174006332242907584321057974282610501054573921540890581754269908140610695372072922555896449730224609375 : Int) = (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457 : Int) * 2097547401695 * 7253396340543330880562668637643309874301716361652582709572640081271402004946012023180402135947093712156977739085027114123389846759232369511962890625 := rfl
  have hBridge32 : ((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) = N3.frac (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457) (15214342647570685073084881980503990095041302206863243798750174006332242907584321057974282610501054573921540890581754269908140610695372072922555896449730224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097547401695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101475853857 : Int) * (-101475853857 : Int) * (4399705102357445688873025 : Int) = (10297348916007221776449 : Int) * 2097547401695 * 2097547401695 := rfl
  have hBridge37 : (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) = N3.frac (10297348916007221776449) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082P02LogY ^ 2) = (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogY) := pow_two q11EdgeS000G036082P02LogY
  have hBridge39 : (q11EdgeS000G036082P02LogY ^ 2) = N3.frac (10297348916007221776449) (4399705102357445688873025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4399705102357445688873025 - (10297348916007221776449 : Int) * 1) * (4399705102357445688873025 : Int) = (4389407753441438467096576 : Int) * 1 * 4399705102357445688873025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2)) = N3.frac (4389407753441438467096576) (4399705102357445688873025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15214342647570685073084881980503990095041302206863243798750174006332242907584321057974282610501054573921540890581754269908140610695372072922555896449730224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4399705102357445688873025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15178734034919400997665688968636325678720918880631538336525187686461083653946091100507959592774367277084425870143039117922228847448318656355423276236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4389407753441438467096576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457 : Int) * 4399705102357445688873025 * (15178734034919400997665688968636325678720918880631538336525187686461083653946091100507959592774367277084425870143039117922228847448318656355423276236800000000000 : Int) = (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457 : Int) * 15214342647570685073084881980503990095041302206863243798750174006332242907584321057974282610501054573921540890581754269908140610695372072922555896449730224609375 * (4389407753441438467096576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))) = N3.frac (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457) (15178734034919400997665688968636325678720918880631538336525187686461083653946091100507959592774367277084425870143039117922228847448318656355423276236800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15178734034919400997665688968636325678720918880631538336525187686461083653946091100507959592774367277084425870143039117922228847448318656355423276236800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457 : Int) * (7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000 : Int) = (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457 : Int) * 1 * 15178734034919400997665688968636325678720918880631538336525187686461083653946091100507959592774367277084425870143039117922228847448318656355423276236800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2)))) = N3.frac (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457) (7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G036082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G036082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G036082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((31188617935 : Int) * 1099511627776 - (998035773919 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G036082P02LogUp - q11EdgeS000G036082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998035773919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998035773919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998035773919 : Int) = (1 : Int) * 1099511627776 * (998035773919 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082P02LogUp - q11EdgeS000G036082P02LogDown) / q11EdgeS000G036082P02LogDown) = N3.frac (1) (998035773919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16696607438411341097432257865499958246593010768694692170177706455107192019340700210558755552051804004792868457157343029714451732193150521990965603860480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3683344981990839875562660837505442965302329473301228393140632440174662815014890873581950522371306550444457690599223989491267394977596936 : Int) * 7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000 - (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457 : Int) * 38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125) * (16696607438411341097432257865499958246593010768694692170177706455107192019340700210558755552051804004792868457157343029714451732193150521990965603860480000000000 : Int) = (-1616770302255021074898465600837943344440821592403323054867056098616259682403122342034316009331927890699733015571982247057338407839652285061717405666324618467119 : Int) * 38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 * 7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) = N3.frac (-1616770302255021074898465600837943344440821592403323054867056098616259682403122342034316009331927890699733015571982247057338407839652285061717405666324618467119) (16696607438411341097432257865499958246593010768694692170177706455107192019340700210558755552051804004792868457157343029714451732193150521990965603860480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16696607438411341097432257865499958246593010768694692170177706455107192019340700210558755552051804004792868457157343029714451732193150521990965603860480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1616770302255021074898465600837943344440821592403323054867056098616259682403122342034316009331927890699733015571982247057338407839652285061717405666324618467119 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 16696607438411341097432257865499958246593010768694692170177706455107192019340700210558755552051804004792868457157343029714451732193150521990965603860480000000000) * (815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 : Int) = (1051252072238625121344674232598513442501717315978300862523397627280560543515951708430547954911215492435266678718784618461768268605765454828331287109766876381357541337709 : Int) * 16696607438411341097432257865499958246593010768694692170177706455107192019340700210558755552051804004792868457157343029714451732193150521990965603860480000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) + ((q11EdgeS000G036082P02LogK : Rat) * L2.lo)) = N3.frac (1051252072238625121344674232598513442501717315978300862523397627280560543515951708430547954911215492435266678718784618461768268605765454828331287109766876381357541337709) (815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3683344981990839875562660837505442965302329473301228393140632440174662815014890873581950522371306550444457690599223989491267394977596936 : Int) * 7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000 + (120980475254692362263565417389325567816425240339619918620752133387524964424733230947784738761393605572832573579720353897895210305361552394135457 : Int) * 38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125) * (83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000 : Int) = (-8083851511275102712921872400957746923764925396854123312979993021443088755468677184622362702528558602234412327200588632970073285350475671613960310377470421355541 : Int) * 38038406036260034674176419680121353757971421937076058267839440543750081801607793750577084974666065616284892494125475056160641754345703125 * 7589367017459700498832844484318162839360459440315769168262593843230541826973045550253979796387183638542212935071519558961114423724159328177711638118400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) = N3.frac (-8083851511275102712921872400957746923764925396854123312979993021443088755468677184622362702528558602234412327200588632970073285350475671613960310377470421355541) (83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998035773919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8083851511275102712921872400957746923764925396854123312979993021443088755468677184622362702528558602234412327200588632970073285350475671613960310377470421355541 : Int) * 998035773919 + (1 : Int) * 83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000) * (83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000 : Int) = (-8083851511191455373444007011350111089775553495054835527240545397699108822942933538652324822527308420554692012145006579450127154157298727149429437647870421355541 : Int) * 83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000 * 998035773919 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) + ((q11EdgeS000G036082P02LogUp - q11EdgeS000G036082P02LogDown) / q11EdgeS000G036082P02LogDown)) = N3.frac (-8083851511191455373444007011350111089775553495054835527240545397699108822942933538652324822527308420554692012145006579450127154157298727149429437647870421355541) (83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8083851511191455373444007011350111089775553495054835527240545397699108822942933538652324822527308420554692012145006579450127154157298727149429437647870421355541 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000) * (815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 : Int) = (1051252072239442015887792270364370073784948537126902223163638498404282579753983497845297243430021527933797544160536793226265276121512877957787362383259885914560311416211 : Int) * 83483037192056705487161289327499791232965053843473460850888532275535960096703501052793777760259020023964342285786715148572258660965752609954828019302400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) + ((q11EdgeS000G036082P02LogUp - q11EdgeS000G036082P02LogDown) / q11EdgeS000G036082P02LogDown)) + ((q11EdgeS000G036082P02LogK : Rat) * L2.hi)) = N3.frac (1051252072239442015887792270364370073784948537126902223163638498404282579753983497845297243430021527933797544160536793226265276121512877957787362383259885914560311416211) (815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417778569170 : Int) * 815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 ≤ (1051252072238625121344674232598513442501717315978300862523397627280560543515951708430547954911215492435266678718784618461768268605765454828331287109766876381357541337709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373980330361680130539790765664726684560709114555231651381032083700136600081185241622845953215883380622841736051289098390091365029747292591349740033398816877631120605184 rfl
  have hInt115 : (1051252072238625121344674232598513442501717315978300862523397627280560543515951708430547954911215492435266678718784618461768268605765454828331287109766876381357541337709 : Int) * 1099511627776 < ((1417778569170 : Int)+1) * 815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 441283704716998633983268700424138464198715239384938864740926239303144260238184885845843282724146111798685044083346791732684598456246385240240377342601183122368879394815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) + ((q11EdgeS000G036082P02LogK : Rat) * L2.lo))) = N3.frac (1417778569170) 1099511627776 := root129_rdn_cert (1417778569170 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417778569172 : Int)-1) * 815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 < (1051252072239442015887792270364370073784948537126902223163638498404282579753983497845297243430021527933797544160536793226265276121512877957787362383259885914560311416211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456901344108046888460798316845265193884203183894718873226924112536447917606851716404448796278765406640273944816787395787670559889434912210442919866262464563632444276735 rfl
  have hInt119 : (1051252072239442015887792270364370073784948537126902223163638498404282579753983497845297243430021527933797544160536793226265276121512877957787362383259885914560311416211 : Int) * 1099511627776 ≤ (1417778569172 : Int) * 815264035078678764523059466088865148759424353940170516121958323003280860319370127468689235940029492421526780134635890122775963485993677831590117376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358362690970631876062261149243599954875221170045451642895034210466832942712518411064240439661264085781252835317848494335105403596558765621147197509737535436367555723264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) + ((q11EdgeS000G036082P02LogUp - q11EdgeS000G036082P02LogDown) / q11EdgeS000G036082P02LogDown)) + ((q11EdgeS000G036082P02LogK : Rat) * L2.hi))) = N3.frac (1417778569172) 1099511627776 := root129_rup_cert (1417778569172 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082P02LogPositive.lo = N3.frac (708889284585) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G036082P02LogPositive.hi = N3.frac (354444642293) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417778569170 : Int) * 549755813888 = (708889284585 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) + ((q11EdgeS000G036082P02LogK : Rat) * L2.lo))) = q11EdgeS000G036082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417778569172 : Int) * 274877906944 = (354444642293 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082P02LogY * q11EdgeS000G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P02LogY) * q11EdgeS000G036082P02LogP6) / ((1 : Rat) - (q11EdgeS000G036082P02LogY ^ 2))))) + ((q11EdgeS000G036082P02LogUp - q11EdgeS000G036082P02LogDown) / q11EdgeS000G036082P02LogDown)) + ((q11EdgeS000G036082P02LogK : Rat) * L2.hi))) = q11EdgeS000G036082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082P02LogValue : QI := ⟨((708889284585 : Rat) / 549755813888), ((354444642293 : Rat) / 274877906944)⟩
theorem q11EdgeS000G036082P02LogValue_exact : logI q11EdgeS000G036082P02LogArgument = q11EdgeS000G036082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P02LogArgument q11EdgeS000G036082P02LogK q11EdgeS000G036082P02LogPositive q11EdgeS000G036082P02LogValue q11EdgeS000G036082P02LogK_exact q11EdgeS000G036082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P02LogArgument = N3.frac (145461175012651221608554485282393531785401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (145461175012651221608554485282393531785401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145461175012651221608554485282393531785400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P02LogPositive.lo = N3.frac (708889284585) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G036082P02LogPositive.hi = N3.frac (354444642293) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G036082P02LogValue.lo = N3.frac (708889284585) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G036082P02LogValue.hi = N3.frac (354444642293) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (708889284585 : Int) * 549755813888 = (708889284585 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G036082P02LogPositive.lo = q11EdgeS000G036082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (354444642293 : Int) * 274877906944 = (354444642293 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G036082P02LogPositive.hi = q11EdgeS000G036082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P02AtanMagnitude : Rat := ((381178030688488247701 : Rat) / 12825128970000000000)
def q11EdgeS000G036082P02AtanReduced : Rat := ((12825128970000000000 : Rat) / 381178030688488247701)
def q11EdgeS000G036082P02AtanRatio : Rat := ((12825128970000000000 : Rat) / 381178030688488247701)
def q11EdgeS000G036082P02AtanDown : Rat := ((9248551395 : Rat) / 274877906944)
def q11EdgeS000G036082P02AtanUp : Rat := ((36994205581 : Rat) / 1099511627776)
def q11EdgeS000G036082P02AtanIndex : Nat := 0
theorem q11EdgeS000G036082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P02AtanArgument = q11EdgeS000G036082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P02AtanArgument = N3.frac (381178030688488247701) (12825128970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (0 : Int) * 12825128970000000000 ≤ (381178030688488247701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381178030688488247701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P02AtanMagnitude = N3.frac (381178030688488247701) (12825128970000000000) := rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (381178030688488247701 : Int) * 12825128970000000000 = (381178030688488247701 : Int) * 12825128970000000000 := rfl
  have hBridge11 : q11EdgeS000G036082P02AtanArgument = q11EdgeS000G036082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P02AtanMagnitude = q11EdgeS000G036082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P02AtanMagnitude = N3.frac (381178030688488247701) (12825128970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (1 : Int) * 12825128970000000000 < (381178030688488247701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368352901718488247700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12825128970000000000 * (381178030688488247701 : Int) = (12825128970000000000 : Int) * 1 * (381178030688488247701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P02AtanMagnitude) = N3.frac (12825128970000000000) (381178030688488247701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P02AtanReduced = N3.frac (12825128970000000000) (381178030688488247701) := rfl
  have hInt14 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12825128970000000000 : Int) * 381178030688488247701 = (12825128970000000000 : Int) * 381178030688488247701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P02AtanMagnitude) = q11EdgeS000G036082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P02AtanIndex_exact : atIdx q11EdgeS000G036082P02AtanReduced = q11EdgeS000G036082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P02AtanReduced = N3.frac (12825128970000000000) (381178030688488247701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (381178030688488247701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381178030688488247700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12825128970000000000 : Int) * 8 < (1 : Int) * 381178030688488247701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278576998928488247700 rfl
  have hBridge13 : q11EdgeS000G036082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P02AtanIndex]
theorem q11EdgeS000G036082P02AtanRatio_exact : (q11EdgeS000G036082P02AtanReduced - (q11EdgeS000G036082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P02AtanReduced * ((q11EdgeS000G036082P02AtanIndex : Rat) / 4)) = q11EdgeS000G036082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P02AtanReduced = N3.frac (12825128970000000000) (381178030688488247701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12825128970000000000 : Int) * 1 - (0 : Int) * 381178030688488247701) * (381178030688488247701 : Int) = (12825128970000000000 : Int) * 381178030688488247701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P02AtanReduced - ((q11EdgeS000G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12825128970000000000) (381178030688488247701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825128970000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 381178030688488247701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P02AtanReduced * ((q11EdgeS000G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P02AtanReduced * ((q11EdgeS000G036082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12825128970000000000 : Int) * 1 * (381178030688488247701 : Int) = (12825128970000000000 : Int) * 381178030688488247701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P02AtanReduced - ((q11EdgeS000G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P02AtanReduced * ((q11EdgeS000G036082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12825128970000000000) (381178030688488247701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P02AtanRatio = N3.frac (12825128970000000000) (381178030688488247701) := rfl
  have hInt35 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (381178030688488247701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12825128970000000000 : Int) * 381178030688488247701 = (12825128970000000000 : Int) * 381178030688488247701 := rfl
  have hBridge38 : ((q11EdgeS000G036082P02AtanReduced - ((q11EdgeS000G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P02AtanReduced * ((q11EdgeS000G036082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P02AtanDown_exact : rdn q11EdgeS000G036082P02AtanRatio = q11EdgeS000G036082P02AtanDown := by
  have hBridge1 : q11EdgeS000G036082P02AtanRatio = N3.frac (12825128970000000000) (381178030688488247701) := rfl
  have hInt2 : 0 < (381178030688488247701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36994205580 : Int) * 381178030688488247701 ≤ (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372351095855243628420 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 < ((36994205580 : Int)+1) * 381178030688488247701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8826934833244619280 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P02AtanRatio) = N3.frac (36994205580) 1099511627776 := root129_rdn_cert (36994205580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36994205580 : Int) * 274877906944 = (9248551395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P02AtanRatio) = q11EdgeS000G036082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P02AtanUp_exact : rup q11EdgeS000G036082P02AtanRatio = q11EdgeS000G036082P02AtanUp := by
  have hBridge1 : q11EdgeS000G036082P02AtanRatio = N3.frac (12825128970000000000) (381178030688488247701) := rfl
  have hInt2 : 0 < (381178030688488247701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36994205581 : Int)-1) * 381178030688488247701 < (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372351095855243628419 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 ≤ (36994205581 : Int) * 381178030688488247701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8826934833244619281 rfl
  have hBridge5 : (rup q11EdgeS000G036082P02AtanRatio) = N3.frac (36994205581) 1099511627776 := root129_rup_cert (36994205581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P02AtanUp = N3.frac (36994205581) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36994205581 : Int) * 1099511627776 = (36994205581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P02AtanRatio) = q11EdgeS000G036082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P02AtanH0 : Rat := ((189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS000G036082P02AtanH1 : Rat := ((2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477 : Rat) / (231 * 2 ^ 304))
def q11EdgeS000G036082P02AtanH2 : Rat := ((33187820180319741710560326493053233107336275291449478004347041870825237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G036082P02AtanH3 : Rat := ((62743656036473327365324077148451985127366472631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G036082P02AtanH4 : Rat := ((830366679658903949596271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G036082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P02AtanP1 : Rat := ((85535702905956446025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G036082P02AtanP2 : Rat := ((7316356471616046005104051194248738300625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G036082P02AtanP3 : Rat := ((625809693510221876388152429090969423429490284424523036265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G036082P02AtanP4 : Rat := ((53529072019757998193132960647118729568802179252555629176658995134697812875390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G036082P02AtanP5 : Rat := ((4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G036082P02AtanP6 : Rat := ((391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G036082P02AtanH6_exact : hsum (-q11EdgeS000G036082P02AtanDown ^ 2) 6 0 = q11EdgeS000G036082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge8 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (-85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P02AtanH5_exact : hsum (-q11EdgeS000G036082P02AtanDown ^ 2) 5 1 = q11EdgeS000G036082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge8 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (-85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-85535702905956446025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH6)) = q11EdgeS000G036082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P02AtanDown ^ 2) 5 0 q11EdgeS000G036082P02AtanH6 q11EdgeS000G036082P02AtanH5 q11EdgeS000G036082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8ba7c21fb934b46 : q11EdgeS000G036082P02AtanH4 = N3.frac (830366679658903949596271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanH4_exact : hsum (-q11EdgeS000G036082P02AtanDown ^ 2) 4 2 = q11EdgeS000G036082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge8 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (-85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P02AtanH4 = N3.frac (830366679658903949596271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d8ba7c21fb934b46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-85535702905956446025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-85535702905956446025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH5) = N3.frac (-85535702905956446025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-85535702905956446025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830366679658903949596271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH5)) = N3.frac (830366679658903949596271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830366679658903949596271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830366679658903949596271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH5)) = q11EdgeS000G036082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P02AtanDown ^ 2) 4 1 q11EdgeS000G036082P02AtanH5 q11EdgeS000G036082P02AtanH4 q11EdgeS000G036082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_18034a4c23633eac : q11EdgeS000G036082P02AtanH3 = N3.frac (62743656036473327365324077148451985127366472631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanH3_exact : hsum (-q11EdgeS000G036082P02AtanDown ^ 2) 3 3 = q11EdgeS000G036082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge8 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (-85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P02AtanH3 = N3.frac (62743656036473327365324077148451985127366472631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_18034a4c23633eac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P02AtanH4 = N3.frac (830366679658903949596271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d8ba7c21fb934b46
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-85535702905956446025 : Int) * (830366679658903949596271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-7891777512701057320072215332257267639196975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH4) = N3.frac (-7891777512701057320072215332257267639196975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-7891777512701057320072215332257267639196975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62743656036473327365324077148451985127366472631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH4)) = N3.frac (62743656036473327365324077148451985127366472631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62743656036473327365324077148451985127366472631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62743656036473327365324077148451985127366472631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH4)) = q11EdgeS000G036082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P02AtanDown ^ 2) 3 2 q11EdgeS000G036082P02AtanH4 q11EdgeS000G036082P02AtanH3 q11EdgeS000G036082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5dbf379fef578636 : q11EdgeS000G036082P02AtanH2 = N3.frac (33187820180319741710560326493053233107336275291449478004347041870825237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanH2_exact : hsum (-q11EdgeS000G036082P02AtanDown ^ 2) 2 4 = q11EdgeS000G036082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge8 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (-85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P02AtanH2 = N3.frac (33187820180319741710560326493053233107336275291449478004347041870825237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5dbf379fef578636
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P02AtanH3 = N3.frac (62743656036473327365324077148451985127366472631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_18034a4c23633eac
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-85535702905956446025 : Int) * (62743656036473327365324077148451985127366472631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-5366822721969303293887218830990376516937327424101458474521191241775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH3) = N3.frac (-5366822721969303293887218830990376516937327424101458474521191241775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-5366822721969303293887218830990376516937327424101458474521191241775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33187820180319741710560326493053233107336275291449478004347041870825237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH3)) = N3.frac (33187820180319741710560326493053233107336275291449478004347041870825237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33187820180319741710560326493053233107336275291449478004347041870825237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33187820180319741710560326493053233107336275291449478004347041870825237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH3)) = q11EdgeS000G036082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P02AtanDown ^ 2) 2 3 q11EdgeS000G036082P02AtanH3 q11EdgeS000G036082P02AtanH2 q11EdgeS000G036082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f90313f63b8a6a07 : q11EdgeS000G036082P02AtanH1 = N3.frac (2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanH1_exact : hsum (-q11EdgeS000G036082P02AtanDown ^ 2) 1 5 = q11EdgeS000G036082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge8 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (-85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P02AtanH1 = N3.frac (2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f90313f63b8a6a07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P02AtanH2 = N3.frac (33187820180319741710560326493053233107336275291449478004347041870825237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5dbf379fef578636
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-85535702905956446025 : Int) * (33187820180319741710560326493053233107336275291449478004347041870825237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-567748705408027062710141237635538803643161714835525003247594688340817104025214569279666585 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH2) = N3.frac (-567748705408027062710141237635538803643161714835525003247594688340817104025214569279666585) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-567748705408027062710141237635538803643161714835525003247594688340817104025214569279666585 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH2)) = N3.frac (2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH2)) = q11EdgeS000G036082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P02AtanDown ^ 2) 1 4 q11EdgeS000G036082P02AtanH2 q11EdgeS000G036082P02AtanH1 q11EdgeS000G036082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87565a0ee697d7f7 : q11EdgeS000G036082P02AtanH0 = N3.frac (189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanH0_exact : hsum (-q11EdgeS000G036082P02AtanDown ^ 2) 0 6 = q11EdgeS000G036082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge8 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (-85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P02AtanH0 = N3.frac (189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87565a0ee697d7f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P02AtanH1 = N3.frac (2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f90313f63b8a6a07
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-85535702905956446025 : Int) * (2507925076727862777094594664407447278004479575851926885773982249539575309996355178310106567477 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-71505711424464165002601890885350391452200272729551761598620826044616613708904732683408577329794958354824923642975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH1) = N3.frac (-71505711424464165002601890885350391452200272729551761598620826044616613708904732683408577329794958354824923642975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-71505711424464165002601890885350391452200272729551761598620826044616613708904732683408577329794958354824923642975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH1)) = N3.frac (189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P02AtanDown ^ 2)) * q11EdgeS000G036082P02AtanH1)) = q11EdgeS000G036082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P02AtanDown ^ 2) 0 5 q11EdgeS000G036082P02AtanH1 q11EdgeS000G036082P02AtanH0 q11EdgeS000G036082P02AtanH1_exact hBridge33
theorem q11EdgeS000G036082P02AtanP0_exact : (q11EdgeS000G036082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a1f88a7eb43d702 : q11EdgeS000G036082P02AtanP1 = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanP1_exact : (q11EdgeS000G036082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P02AtanP1 = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6a1f88a7eb43d702
  have hBridge2 : q11EdgeS000G036082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge10 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (85535702905956446025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P02AtanP0 * (q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85535702905956446025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (85535702905956446025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P02AtanP0 * (q11EdgeS000G036082P02AtanDown ^ 2)) = q11EdgeS000G036082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02AtanDown ^ 2) 0 q11EdgeS000G036082P02AtanP0 q11EdgeS000G036082P02AtanP1 q11EdgeS000G036082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76e141bf011cf535 : q11EdgeS000G036082P02AtanP2 = N3.frac (7316356471616046005104051194248738300625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanP2_exact : (q11EdgeS000G036082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P02AtanP2 = N3.frac (7316356471616046005104051194248738300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76e141bf011cf535
  have hBridge2 : q11EdgeS000G036082P02AtanP1 = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6a1f88a7eb43d702
  have hBridge3 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge10 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85535702905956446025 : Int) * (85535702905956446025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (7316356471616046005104051194248738300625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P02AtanP1 * (q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (7316356471616046005104051194248738300625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7316356471616046005104051194248738300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (7316356471616046005104051194248738300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P02AtanP1 * (q11EdgeS000G036082P02AtanDown ^ 2)) = q11EdgeS000G036082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02AtanDown ^ 2) 1 q11EdgeS000G036082P02AtanP1 q11EdgeS000G036082P02AtanP2 q11EdgeS000G036082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e154cfa810d0ef81 : q11EdgeS000G036082P02AtanP3 = N3.frac (625809693510221876388152429090969423429490284424523036265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanP3_exact : (q11EdgeS000G036082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P02AtanP3 = N3.frac (625809693510221876388152429090969423429490284424523036265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e154cfa810d0ef81
  have hBridge2 : q11EdgeS000G036082P02AtanP2 = N3.frac (7316356471616046005104051194248738300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76e141bf011cf535
  have hBridge3 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge10 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7316356471616046005104051194248738300625 : Int) * (85535702905956446025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (625809693510221876388152429090969423429490284424523036265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P02AtanP2 * (q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (625809693510221876388152429090969423429490284424523036265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (625809693510221876388152429090969423429490284424523036265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (625809693510221876388152429090969423429490284424523036265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P02AtanP2 * (q11EdgeS000G036082P02AtanDown ^ 2)) = q11EdgeS000G036082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02AtanDown ^ 2) 2 q11EdgeS000G036082P02AtanP2 q11EdgeS000G036082P02AtanP3 q11EdgeS000G036082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_496e73a01e3c0cab : q11EdgeS000G036082P02AtanP4 = N3.frac (53529072019757998193132960647118729568802179252555629176658995134697812875390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanP4_exact : (q11EdgeS000G036082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P02AtanP4 = N3.frac (53529072019757998193132960647118729568802179252555629176658995134697812875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_496e73a01e3c0cab
  have hBridge2 : q11EdgeS000G036082P02AtanP3 = N3.frac (625809693510221876388152429090969423429490284424523036265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e154cfa810d0ef81
  have hBridge3 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge10 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (625809693510221876388152429090969423429490284424523036265625 : Int) * (85535702905956446025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (53529072019757998193132960647118729568802179252555629176658995134697812875390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P02AtanP3 * (q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (53529072019757998193132960647118729568802179252555629176658995134697812875390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53529072019757998193132960647118729568802179252555629176658995134697812875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (53529072019757998193132960647118729568802179252555629176658995134697812875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P02AtanP3 * (q11EdgeS000G036082P02AtanDown ^ 2)) = q11EdgeS000G036082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02AtanDown ^ 2) 3 q11EdgeS000G036082P02AtanP3 q11EdgeS000G036082P02AtanP4 q11EdgeS000G036082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d2cacdb48bf7bd10 : q11EdgeS000G036082P02AtanP5 = N3.frac (4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanP5_exact : (q11EdgeS000G036082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P02AtanP5 = N3.frac (4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d2cacdb48bf7bd10
  have hBridge2 : q11EdgeS000G036082P02AtanP4 = N3.frac (53529072019757998193132960647118729568802179252555629176658995134697812875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_496e73a01e3c0cab
  have hBridge3 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge10 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53529072019757998193132960647118729568802179252555629176658995134697812875390625 : Int) * (85535702905956446025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P02AtanP4 * (q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P02AtanP4 * (q11EdgeS000G036082P02AtanDown ^ 2)) = q11EdgeS000G036082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02AtanDown ^ 2) 4 q11EdgeS000G036082P02AtanP4 q11EdgeS000G036082P02AtanP5 q11EdgeS000G036082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0d5ccfd6960ce89 : q11EdgeS000G036082P02AtanP6 = N3.frac (391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanP6_exact : (q11EdgeS000G036082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P02AtanP6 = N3.frac (391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b0d5ccfd6960ce89
  have hBridge2 : q11EdgeS000G036082P02AtanP5 = N3.frac (4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d2cacdb48bf7bd10
  have hBridge3 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9248551395 : Int) * (9248551395 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (85535702905956446025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P02AtanDown ^ 2) = (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanDown) := pow_two q11EdgeS000G036082P02AtanDown
  have hBridge10 : (q11EdgeS000G036082P02AtanDown ^ 2) = N3.frac (85535702905956446025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4578646801113566091600583991908783399165520097862284067597497870954742097739772348523126808603515625 : Int) * (85535702905956446025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P02AtanP5 * (q11EdgeS000G036082P02AtanDown ^ 2)) = N3.frac (391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P02AtanP5 * (q11EdgeS000G036082P02AtanDown ^ 2)) = q11EdgeS000G036082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P02AtanDown ^ 2) 5 q11EdgeS000G036082P02AtanP5 q11EdgeS000G036082P02AtanP6 q11EdgeS000G036082P02AtanP5_exact hBridge19
def q11EdgeS000G036082P02AtanSeries : QI := ⟨((1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Rat) / (1001 * 2 ^ 494)), ((1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G036082P02AtanShifted : QI := ⟨((1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Rat) / (1001 * 2 ^ 494)), ((1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G036082P02AtanPositive : QI := ⟨((7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G036082P02AtanValue : QI := ⟨((422532142739 : Rat) / 274877906944), ((845064285479 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d0bcce12bb0bd54a : q11EdgeS000G036082P02AtanSeries.lo = N3.frac (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_325a63c4a4a124db : q11EdgeS000G036082P02AtanSeries.hi = N3.frac (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanSeries_exact : atser q11EdgeS000G036082P02AtanRatio = q11EdgeS000G036082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P02AtanRatio q11EdgeS000G036082P02AtanDown q11EdgeS000G036082P02AtanUp q11EdgeS000G036082P02AtanH0 q11EdgeS000G036082P02AtanP6 q11EdgeS000G036082P02AtanSeries
    q11EdgeS000G036082P02AtanDown_exact q11EdgeS000G036082P02AtanUp_exact q11EdgeS000G036082P02AtanH0_exact q11EdgeS000G036082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P02AtanDown = N3.frac (9248551395) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G036082P02AtanUp = N3.frac (36994205581) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P02AtanH0 = N3.frac (189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87565a0ee697d7f7
  have hBridge7 : q11EdgeS000G036082P02AtanP6 = N3.frac (391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b0d5ccfd6960ce89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9248551395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9248551395 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (9248551395 : Int) * (189550649108723967044090278591055791045494044966385410327902541181887919411621421334747747774303861563027072279708577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (1753068920237644552075555172569247670796632458038056514795770454671794465807998875497364044651146124012620909755264590006814915 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanH0) = N3.frac (1753068920237644552075555172569247670796632458038056514795770454671794465807998875497364044651146124012620909755264590006814915) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9248551395 : Int) * (391637772491357840909033604118294785137757740055272705625392507605229306911786265639891656969500969695185158945556640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3622082067109640184983430807470132980107034613960239758717148223634891615733884009025660551714139665728257426549224597703857421875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanP6) = N3.frac (3622082067109640184983430807470132980107034613960239758717148223634891615733884009025660551714139665728257426549224597703857421875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3622082067109640184983430807470132980107034613960239758717148223634891615733884009025660551714139665728257426549224597703857421875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3622082067109640184983430807470132980107034613960239758717148223634891615733884009025660551714139665728257426549224597703857421875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanP6) / (13 : Rat)) = N3.frac (3622082067109640184983430807470132980107034613960239758717148223634891615733884009025660551714139665728257426549224597703857421875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1753068920237644552075555172569247670796632458038056514795770454671794465807998875497364044651146124012620909755264590006814915 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3622082067109640184983430807470132980107034613960239758717148223634891615733884009025660551714139665728257426549224597703857421875 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanH0) - ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanP6) / (13 : Rat))) = N3.frac (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1753068920237644552075555172569247670796632458038056514795770454671794465807998875497364044651146124012620909755264590006814915 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3622082067109640184983430807470132980107034613960239758717148223634891615733884009025660551714139665728257426549224597703857421875 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1721955853506872277726900951215287194049713224693936309219801112568298119447979794335883375781224860592863853167677073659676283459415195896307997259095 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanH0) + ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanP6) / (13 : Rat))) = N3.frac (1721955853506872277726900951215287194049713224693936309219801112568298119447979794335883375781224860592863853167677073659676283459415195896307997259095) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36994205581 : Int) * 274877906944 - (9248551395 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G036082P02AtanUp - q11EdgeS000G036082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((1721955853506872277726900951215287194049713224693936309219801112568298119447979794335883375781224860592863853167677073659676283459415195896307997259095 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanH0) + ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P02AtanUp - q11EdgeS000G036082P02AtanDown)) = N3.frac (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P02AtanSeries.lo = N3.frac (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0bcce12bb0bd54a
  have hBridge52 : q11EdgeS000G036082P02AtanSeries.hi = N3.frac (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_325a63c4a4a124db
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanH0) - ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanP6) / (13 : Rat))) = q11EdgeS000G036082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanH0) + ((q11EdgeS000G036082P02AtanDown * q11EdgeS000G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P02AtanUp - q11EdgeS000G036082P02AtanDown)) = q11EdgeS000G036082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_50635e3264b3631d : q11EdgeS000G036082P02AtanShifted.lo = N3.frac (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca2fa494f37276d2 : q11EdgeS000G036082P02AtanShifted.hi = N3.frac (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanShifted_exact : atanS q11EdgeS000G036082P02AtanReduced = q11EdgeS000G036082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P02AtanReduced q11EdgeS000G036082P02AtanRatio q11EdgeS000G036082P02AtanIndex q11EdgeS000G036082P02AtanSeries q11EdgeS000G036082P02AtanShifted
    q11EdgeS000G036082P02AtanIndex_exact q11EdgeS000G036082P02AtanRatio_exact q11EdgeS000G036082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P02AtanSeries.lo = N3.frac (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0bcce12bb0bd54a
  have hBridge5 : q11EdgeS000G036082P02AtanSeries.hi = N3.frac (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_325a63c4a4a124db
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P02AtanSeries.lo) = N3.frac (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P02AtanSeries.hi) = N3.frac (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P02AtanShifted.lo = N3.frac (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_50635e3264b3631d
  have hBridge17 : q11EdgeS000G036082P02AtanShifted.hi = N3.frac (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca2fa494f37276d2
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P02AtanSeries.lo) = q11EdgeS000G036082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P02AtanSeries.hi) = q11EdgeS000G036082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9878cce476626c0e : q11EdgeS000G036082P02AtanPositive.lo = N3.frac (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd55e1275c1bba7e : q11EdgeS000G036082P02AtanPositive.hi = N3.frac (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P02AtanPositive_exact : atanP q11EdgeS000G036082P02AtanMagnitude = q11EdgeS000G036082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P02AtanMagnitude q11EdgeS000G036082P02AtanReduced q11EdgeS000G036082P02AtanShifted q11EdgeS000G036082P02AtanPositive
    q11EdgeS000G036082P02AtanReduced_exact q11EdgeS000G036082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P02AtanMagnitude = N3.frac (381178030688488247701) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (1 : Int) * 12825128970000000000 < (381178030688488247701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368352901718488247700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P02AtanShifted.lo = N3.frac (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_50635e3264b3631d
  have hBridge24 : q11EdgeS000G036082P02AtanShifted.hi = N3.frac (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca2fa494f37276d2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (1721955853553436473760174711051439074478250347182767989350873456782171507568288269689580100341193964065790402231761763843860119882549156615043566581079 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P02AtanShifted.hi) = N3.frac (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (1721955853506872277169100312880402605562264880343535830283317782018421196605538967896110066958206723202912128203699565137524639770834607849913954290345 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P02AtanShifted.lo) = N3.frac (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P02AtanPositive.lo = N3.frac (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9878cce476626c0e
  have hBridge46 : q11EdgeS000G036082P02AtanPositive.hi = N3.frac (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd55e1275c1bba7e
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P02AtanShifted.hi) = q11EdgeS000G036082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P02AtanShifted.lo) = q11EdgeS000G036082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P02AtanValue_exact : atanI q11EdgeS000G036082P02AtanArgument = q11EdgeS000G036082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P02AtanArgument q11EdgeS000G036082P02AtanMagnitude q11EdgeS000G036082P02AtanPositive q11EdgeS000G036082P02AtanValue
    q11EdgeS000G036082P02AtanMagnitude_exact q11EdgeS000G036082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P02AtanArgument = N3.frac (381178030688488247701) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (0 : Int) * 12825128970000000000 ≤ (381178030688488247701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381178030688488247701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P02AtanPositive.lo = N3.frac (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9878cce476626c0e
  have hBridge10 : q11EdgeS000G036082P02AtanPositive.hi = N3.frac (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd55e1275c1bba7e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1690128570956 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249199375148906768761585645728724228413487811156209919014247534399110082560215268716317698190032834523181496539980031964481482969142413307791184685709442032894738432 rfl
  have hInt13 : (7505367097800674446930500636856616869065396227420465607429454979340020736060220212054917176167707804122146364766725469437969227941022296184291847812885771904880775257 : Int) * 1099511627776 < ((1690128570956 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4633410466829699830633693771494649946671428971355721521626402647764947902687574396503098566132710076618985312917095014157930116491744420429078293714290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P02AtanPositive.lo) = N3.frac (1690128570956) 1099511627776 := root129_rdn_cert (1690128570956 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1690128570958 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249199460480974458770659264857385787378145018500094773306993501245203295382360564164065388927987175036090156387792005293534425911925686697308217718469607343075098623 rfl
  have hInt17 : (7505367097805115154790213597391109785038521751211678929021618805306923646490919543535335667214608224851090571525890892091742146196959647882525672119044690631670591399 : Int) * 1099511627776 ≤ (1690128570958 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4633410381497632140624620152365988387706771764011836667333656680918854689865429101055350875394755736106076653069283040828877173548961147039561260681530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G036082P02AtanPositive.hi) = N3.frac (1690128570958) 1099511627776 := root129_rup_cert (1690128570958 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P02AtanValue.lo = N3.frac (422532142739) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G036082P02AtanValue.hi = N3.frac (845064285479) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690128570956 : Int) * 274877906944 = (422532142739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P02AtanPositive.lo) = q11EdgeS000G036082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690128570958 : Int) * 549755813888 = (845064285479 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P02AtanPositive.hi) = q11EdgeS000G036082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P02 : EV := ⟨⟨((-158901072901 : Rat) / 274877906944), ((-635604291601 : Rat) / 1099511627776)⟩, ⟨((708889284585 : Rat) / 1099511627776), ((354444642293 : Rat) / 549755813888)⟩, ⟨((422532142739 : Rat) / 274877906944), ((845064285479 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G036082P02AtU_exact : edge q11EdgeS000G036082P02U q11EdgeS000G036082Y = q11EdgeS000G036082P02 := by
  refine q11Edge082_exact q11EdgeS000G036082P02U q11EdgeS000G036082Y q11EdgeS000G036082P02LogArgument q11EdgeS000G036082P02AtanArgument q11EdgeS000G036082P02LogValue q11EdgeS000G036082P02AtanValue q11EdgeS000G036082P02
    q11EdgeS000G036082P02LogArgument_exact q11EdgeS000G036082P02AtanArgument_exact q11EdgeS000G036082P02LogValue_exact q11EdgeS000G036082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P02U = N3.frac (381178030688488247701) (200156827609215245000) := rfl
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
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (381178030688488247701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381178030688488247701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P02LogValue.lo = N3.frac (708889284585) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G036082P02LogValue.hi = N3.frac (354444642293) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (708889284585 : Int) * (1099511627776 : Int) = (708889284585 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.lo) = N3.frac (708889284585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (354444642293 : Int) * (549755813888 : Int) = (354444642293 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.hi) = N3.frac (354444642293) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P02AtanValue.lo = N3.frac (422532142739) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G036082P02AtanValue.hi = N3.frac (845064285479) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((708889284585 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390622343191 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390622343191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (381178030688488247701 : Int) * (-390622343191 : Int) * (220074759335088472447904645120000 : Int) = (-148896655520468186306430238753891 : Int) * 200156827609215245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.lo) - (1 : Rat))) = N3.frac (-148896655520468186306430238753891) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85966702865268934549962752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (422532142739 : Int) * (85966702865268934549962752 : Int) = (8467233163434568826296875 : Int) * 40031365521843049 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P02AtanValue.lo) = N3.frac (8467233163434568826296875) (85966702865268934549962752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85966702865268934549962752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-148896655520468186306430238753891 : Int) * 85966702865268934549962752 + (8467233163434568826296875 : Int) * 220074759335088472447904645120000) * (220074759335088472447904645120000 : Int) = (-127220538622075690111110238753891 : Int) * 220074759335088472447904645120000 * 85966702865268934549962752 := rfl
  have hBridge57 : ((q11EdgeS000G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P02AtanValue.lo)) = N3.frac (-127220538622075690111110238753891) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((354444642293 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195311171595 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.hi) - (1 : Rat)) = N3.frac (-195311171595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22007475933508847244790464512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (381178030688488247701 : Int) * (-195311171595 : Int) * (22007475933508847244790464512000 : Int) = (-14889665552008700827574175050619 : Int) * 200156827609215245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.hi) - (1 : Rat))) = N3.frac (-14889665552008700827574175050619) (22007475933508847244790464512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (845064285479 : Int) * (171933405730537869099925504 : Int) = (16934466326889176916609375 : Int) * 40031365521843049 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P02AtanValue.hi) = N3.frac (16934466326889176916609375) (171933405730537869099925504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22007475933508847244790464512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22007475933508847244790464512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-14889665552008700827574175050619 : Int) * 171933405730537869099925504 + (16934466326889176916609375 : Int) * 22007475933508847244790464512000) * (22007475933508847244790464512000 : Int) = (-12722053862166886182248175050619 : Int) * 22007475933508847244790464512000 * 171933405730537869099925504 := rfl
  have hBridge77 : ((q11EdgeS000G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P02AtanValue.hi)) = N3.frac (-12722053862166886182248175050619) (22007475933508847244790464512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220074759335088472447904645120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-635604291604 : Int) * 220074759335088472447904645120000 ≤ (-127220538622075690111110238753891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201776468971538840767924308803584 rfl
  have hInt80 : (-127220538622075690111110238753891 : Int) * 1099511627776 < ((-635604291604 : Int)+1) * 220074759335088472447904645120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18298290363549631679980336316415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P02AtanValue.lo))) = N3.frac (-635604291604) 1099511627776 := root129_rdn_cert (-635604291604 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22007475933508847244790464512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-635604291601 : Int)-1) * 22007475933508847244790464512000 < (-12722053862166886182248175050619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20893938415659535962792741830655 rfl
  have hInt84 : (-12722053862166886182248175050619 : Int) * 1099511627776 ≤ (-635604291601 : Int) * 22007475933508847244790464512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1113537517849311281997722681344 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P02AtanValue.hi))) = N3.frac (-635604291601) 1099511627776 := root129_rup_cert (-635604291601 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P02.g.lo = N3.frac (-158901072901) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-635604291604 : Int) * 274877906944 = (-158901072901 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P02AtanValue.lo))) = q11EdgeS000G036082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P02.g.hi = N3.frac (-635604291601) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-635604291601 : Int) * 1099511627776 = (-635604291601 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P02AtanValue.hi))) = q11EdgeS000G036082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P02.l.lo = N3.frac (708889284585) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (708889284585 : Int) * 1099511627776 = (708889284585 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.lo) = q11EdgeS000G036082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P02.l.hi = N3.frac (354444642293) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (354444642293 : Int) * 549755813888 = (354444642293 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P02LogValue.hi) = q11EdgeS000G036082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P02.a.lo = N3.frac (422532142739) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (422532142739 : Int) * 274877906944 = (422532142739 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G036082P02AtanValue.lo = q11EdgeS000G036082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P02.a.hi = N3.frac (845064285479) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (845064285479 : Int) * 549755813888 = (845064285479 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G036082P02AtanValue.hi = q11EdgeS000G036082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P02_exact : edge (q11EdgeS000G036082X - pinnedEdge 2) q11EdgeS000G036082Y = q11EdgeS000G036082P02 := by
  rw [q11EdgeS000G036082P02U_exact]
  exact q11EdgeS000G036082P02AtU_exact

end Li2Lean.P0.Q11Data
end
