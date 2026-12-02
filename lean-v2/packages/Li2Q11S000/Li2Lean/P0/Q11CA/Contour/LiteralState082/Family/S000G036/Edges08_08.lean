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
def q11EdgeS000G036082P08U : Rat := ((231060409981576813951 : Rat) / 200156827609215245000)
def q11EdgeS000G036082P08LogArgument : Rat := ((53553396993951495417262973604196068230401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082P08AtanArgument : Rat := ((231060409981576813951 : Rat) / 12825128970000000000)
theorem q11EdgeS000G036082P08U_exact : q11EdgeS000G036082X - pinnedEdge 8 = q11EdgeS000G036082P08U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (40 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (231060409981576813951 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 8) = N3.frac (231060409981576813951) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P08U = N3.frac (231060409981576813951) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (231060409981576813951 : Int) * 200156827609215245000 = (231060409981576813951 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 8) = q11EdgeS000G036082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P08LogArgument_exact : q11EdgeS000G036082P08U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P08LogArgument := by
  have hBridge1 : q11EdgeS000G036082P08U = N3.frac (231060409981576813951) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231060409981576813951 : Int) * (231060409981576813951 : Int) * (40062755638585110169598444740410025000000 : Int) = (53388913060854362156362973604196068230401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082P08U * q11EdgeS000G036082P08U) = N3.frac (53388913060854362156362973604196068230401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08U ^ 2) = (q11EdgeS000G036082P08U * q11EdgeS000G036082P08U) := pow_two q11EdgeS000G036082P08U
  have hBridge8 : (q11EdgeS000G036082P08U ^ 2) = N3.frac (53388913060854362156362973604196068230401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((53388913060854362156362973604196068230401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (53553396993951495417262973604196068230401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P08U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (53553396993951495417262973604196068230401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P08LogArgument = N3.frac (53553396993951495417262973604196068230401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53553396993951495417262973604196068230401 : Int) * 40062755638585110169598444740410025000000 = (53553396993951495417262973604196068230401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082P08U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P08AtanArgument_exact : q11EdgeS000G036082P08U / q11EdgeS000G036082Y = q11EdgeS000G036082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P08U = N3.frac (231060409981576813951) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (231060409981576813951 : Int) * 40031365521843049 * (12825128970000000000 : Int) = (231060409981576813951 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P08U / q11EdgeS000G036082Y) = N3.frac (231060409981576813951) (12825128970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P08AtanArgument = N3.frac (231060409981576813951) (12825128970000000000) := rfl
  have hInt10 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231060409981576813951 : Int) * 12825128970000000000 = (231060409981576813951 : Int) * 12825128970000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P08U / q11EdgeS000G036082Y) = q11EdgeS000G036082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P08LogK : Int := 1
def q11EdgeS000G036082P08LogDown : Rat := ((367439669109 : Rat) / 549755813888)
def q11EdgeS000G036082P08LogUp : Rat := ((734879338219 : Rat) / 1099511627776)
def q11EdgeS000G036082P08LogY : Rat := ((-182316144779 : Rat) / 917195482997)
theorem q11EdgeS000G036082P08LogK_exact : logRed q11EdgeS000G036082P08LogArgument = q11EdgeS000G036082P08LogK := by
  have hBridge1 : q11EdgeS000G036082P08LogArgument = N3.frac (53553396993951495417262973604196068230401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9303716904412777065390629337502023070399 : Int) * 53553396993951495417262973604196068230401 + (12436629407026765076387686155390899919143 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P08LogArgument.num = (53553396993951495417262973604196068230401 : Int) ∧ q11EdgeS000G036082P08LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (-9303716904412777065390629337502023070399) (12436629407026765076387686155390899919143) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53553396993951495417262973604196068230401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53553396993951495417262973604196068230401 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53553396993951495417262973604196068230401 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80125511277170220339196889480820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53553396993951495417262973604196068230401 : Int) * 1 * (80125511277170220339196889480820050000000 : Int) = (53553396993951495417262973604196068230401 : Int) * 40062755638585110169598444740410025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P08LogArgument / pow2z (1 : Int)) = N3.frac (53553396993951495417262973604196068230401) (80125511277170220339196889480820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80125511277170220339196889480820050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80125511277170220339196889480820049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53553396993951495417262973604196068230401 : Int) * 3 ≤ (4 : Int) * 80125511277170220339196889480820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159841854126826395104998637110691995308797 rfl
  have hBridge42 : (q11EdgeS000G036082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80125511277170220339196889480820050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80125511277170220339196889480820049999999 rfl
  have hInt45 : (2 : Int) * 80125511277170220339196889480820050000000 ≤ (53553396993951495417262973604196068230401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 409168427514045573395141850948104691203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53553396993951495417262973604196068230401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G036082P08LogDown_exact : rdn (q11EdgeS000G036082P08LogArgument / pow2z q11EdgeS000G036082P08LogK) = q11EdgeS000G036082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogArgument = N3.frac (53553396993951495417262973604196068230401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80125511277170220339196889480820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53553396993951495417262973604196068230401 : Int) * 1 * (80125511277170220339196889480820050000000 : Int) = (53553396993951495417262973604196068230401 : Int) * 40062755638585110169598444740410025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P08LogArgument / pow2z q11EdgeS000G036082P08LogK) = N3.frac (53553396993951495417262973604196068230401) (80125511277170220339196889480820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80125511277170220339196889480820050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734879338218 : Int) * 80125511277170220339196889480820050000000 ≤ (53553396993951495417262973604196068230401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8206458017962810934616575921692419218176 rfl
  have hInt18 : (53553396993951495417262973604196068230401 : Int) * 1099511627776 < ((734879338218 : Int)+1) * 80125511277170220339196889480820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71919053259207409404580313559127630781823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P08LogArgument / pow2z q11EdgeS000G036082P08LogK)) = N3.frac (734879338218) 1099511627776 := root129_rdn_cert (734879338218 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P08LogDown = N3.frac (367439669109) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734879338218 : Int) * 549755813888 = (367439669109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P08LogArgument / pow2z q11EdgeS000G036082P08LogK)) = q11EdgeS000G036082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P08LogUp_exact : rup (q11EdgeS000G036082P08LogArgument / pow2z q11EdgeS000G036082P08LogK) = q11EdgeS000G036082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogArgument = N3.frac (53553396993951495417262973604196068230401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80125511277170220339196889480820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53553396993951495417262973604196068230401 : Int) * 1 * (80125511277170220339196889480820050000000 : Int) = (53553396993951495417262973604196068230401 : Int) * 40062755638585110169598444740410025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P08LogArgument / pow2z q11EdgeS000G036082P08LogK) = N3.frac (53553396993951495417262973604196068230401) (80125511277170220339196889480820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80125511277170220339196889480820050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734879338219 : Int)-1) * 80125511277170220339196889480820050000000 < (53553396993951495417262973604196068230401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8206458017962810934616575921692419218175 rfl
  have hInt18 : (53553396993951495417262973604196068230401 : Int) * 1099511627776 ≤ (734879338219 : Int) * 80125511277170220339196889480820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71919053259207409404580313559127630781824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P08LogArgument / pow2z q11EdgeS000G036082P08LogK)) = N3.frac (734879338219) 1099511627776 := root129_rup_cert (734879338219 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P08LogUp = N3.frac (734879338219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734879338219 : Int) * 1099511627776 = (734879338219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P08LogArgument / pow2z q11EdgeS000G036082P08LogK)) = q11EdgeS000G036082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P08LogY_exact : logCoordinate q11EdgeS000G036082P08LogDown = q11EdgeS000G036082P08LogY := by
  have hBridge1 : q11EdgeS000G036082P08LogDown = N3.frac (367439669109) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367439669109 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182316144779 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P08LogDown - (1 : Rat)) = N3.frac (-182316144779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367439669109 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917195482997 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P08LogDown + (1 : Rat)) = N3.frac (917195482997) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182316144779 : Int) * 549755813888 * (917195482997 : Int) = (-182316144779 : Int) * 549755813888 * (917195482997 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P08LogDown - (1 : Rat)) / (q11EdgeS000G036082P08LogDown + (1 : Rat))) = N3.frac (-182316144779) (917195482997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P08LogDown = ((q11EdgeS000G036082P08LogDown - (1 : Rat)) / (q11EdgeS000G036082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P08LogDown = N3.frac (-182316144779) (917195482997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt23 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182316144779 : Int) * 917195482997 = (-182316144779 : Int) * 917195482997 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P08LogDown = q11EdgeS000G036082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P08LogH0 : Rat := ((1479594132997876021229168085289728053354359000177087073418373057820282084968737513616249432262402565110767725293350834552972 : Rat) / 1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785)
def q11EdgeS000G036082P08LogH1 : Rat := ((592578232280213290360907943879252045144937245971325671668936384140500373574689673337642272586274307 : Rat) / 1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865)
def q11EdgeS000G036082P08LogH2 : Rat := ((424590110023489244866056448668575880362075354663292545737474707872603147872 : Rat) / 2062883406338592004602949770722623177146559650650699799947055451843526015985)
def q11EdgeS000G036082P08LogH3 : Rat := ((72284755325473329424076953764309896946009587449535 : Rat) / 490434330883006966366288354603699210083210228404133)
def q11EdgeS000G036082P08LogH4 : Rat := ((9552875684154796877751668 : Rat) / 83283507848979911494098891)
def q11EdgeS000G036082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P08LogP1 : Rat := ((33239176647077288958841 : Rat) / 841247554030100116102009)
def q11EdgeS000G036082P08LogP2 : Rat := ((1104842864175608205320563396355412725792063281 : Rat) / 707697447161626214092768188461326421476493836081)
def q11EdgeS000G036082P08LogP3 : Rat := ((36724067129595861319967893128997002488746009051332709205049676417321 : Rat) / 595348746418064070592481896312445361369858485036276998541718745120786729)
def q11EdgeS000G036082P08LogP4 : Rat := ((1220677754519761441047380843621671866080415760402473876895000606063468915772665691108484961 : Rat) / 500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561)
def q11EdgeS000G036082P08LogP5 : Rat := ((40574323511639998104000370701562884260070594221453753927617771537181617987681908904896105313534842280816596490201 : Rat) / 421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049)
def q11EdgeS000G036082P08LogP6 : Rat := ((1348657106539063204869505961500601431587904206073108606837893511647365120851349011509795700001250769028306225972372704026047850148817041 : Rat) / 354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441)
theorem q11EdgeS000G036082P08LogH6_exact : hsum (q11EdgeS000G036082P08LogY ^ 2) 6 0 = q11EdgeS000G036082P08LogH6 := by
  have hBridge1 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt2 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge6 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge8 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P08LogH5_exact : hsum (q11EdgeS000G036082P08LogY ^ 2) 5 1 = q11EdgeS000G036082P08LogH5 := by
  have hBridge1 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt2 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge6 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge8 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33239176647077288958841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841247554030100116102009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH6)) = q11EdgeS000G036082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 5 0 q11EdgeS000G036082P08LogH6 q11EdgeS000G036082P08LogH5 q11EdgeS000G036082P08LogH6_exact hBridge32
theorem q11EdgeS000G036082P08LogH4_exact : hsum (q11EdgeS000G036082P08LogY ^ 2) 4 2 = q11EdgeS000G036082P08LogH4 := by
  have hBridge1 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt2 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge6 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge8 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogH4 = N3.frac (9552875684154796877751668) (83283507848979911494098891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9253723094331101277122099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33239176647077288958841 : Int) * (1 : Int) * (9253723094331101277122099 : Int) = (33239176647077288958841 : Int) * 841247554030100116102009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH5) = N3.frac (33239176647077288958841) (9253723094331101277122099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9253723094331101277122099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83283507848979911494098891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9253723094331101277122099 + (33239176647077288958841 : Int) * 9) * (83283507848979911494098891 : Int) = (9552875684154796877751668 : Int) * 9 * 9253723094331101277122099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH5)) = N3.frac (9552875684154796877751668) (83283507848979911494098891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83283507848979911494098891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83283507848979911494098891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9552875684154796877751668 : Int) * 83283507848979911494098891 = (9552875684154796877751668 : Int) * 83283507848979911494098891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH5)) = q11EdgeS000G036082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 4 1 q11EdgeS000G036082P08LogH5 q11EdgeS000G036082P08LogH4 q11EdgeS000G036082P08LogH5_exact hBridge32
theorem q11EdgeS000G036082P08LogH3_exact : hsum (q11EdgeS000G036082P08LogY ^ 2) 3 3 = q11EdgeS000G036082P08LogH3 := by
  have hBridge1 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt2 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge6 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge8 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogH3 = N3.frac (72284755325473329424076953764309896946009587449535) (490434330883006966366288354603699210083210228404133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P08LogH4 = N3.frac (9552875684154796877751668) (83283507848979911494098891) := rfl
  have hInt19 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83283507848979911494098891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70062047269000995195184050657671315726172889772019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33239176647077288958841 : Int) * (9552875684154796877751668 : Int) * (70062047269000995195184050657671315726172889772019 : Int) = (317529722353190604127557586662654459976671096788 : Int) * 841247554030100116102009 * 83283507848979911494098891 := rfl
  have hBridge23 : ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH4) = N3.frac (317529722353190604127557586662654459976671096788) (70062047269000995195184050657671315726172889772019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70062047269000995195184050657671315726172889772019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490434330883006966366288354603699210083210228404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70062047269000995195184050657671315726172889772019 + (317529722353190604127557586662654459976671096788 : Int) * 7) * (490434330883006966366288354603699210083210228404133 : Int) = (72284755325473329424076953764309896946009587449535 : Int) * 7 * 70062047269000995195184050657671315726172889772019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH4)) = N3.frac (72284755325473329424076953764309896946009587449535) (490434330883006966366288354603699210083210228404133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490434330883006966366288354603699210083210228404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490434330883006966366288354603699210083210228404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72284755325473329424076953764309896946009587449535 : Int) * 490434330883006966366288354603699210083210228404133 = (72284755325473329424076953764309896946009587449535 : Int) * 490434330883006966366288354603699210083210228404133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH4)) = q11EdgeS000G036082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 3 2 q11EdgeS000G036082P08LogH4 q11EdgeS000G036082P08LogH3 q11EdgeS000G036082P08LogH4_exact hBridge32
theorem q11EdgeS000G036082P08LogH2_exact : hsum (q11EdgeS000G036082P08LogY ^ 2) 2 4 = q11EdgeS000G036082P08LogH2 := by
  have hBridge1 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt2 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge6 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge8 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogH2 = N3.frac (424590110023489244866056448668575880362075354663292545737474707872603147872) (2062883406338592004602949770722623177146559650650699799947055451843526015985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P08LogH3 = N3.frac (72284755325473329424076953764309896946009587449535) (490434330883006966366288354603699210083210228404133) := rfl
  have hInt19 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490434330883006966366288354603699210083210228404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (412576681267718400920589954144524635429311930130139959989411090368705203197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33239176647077288958841 : Int) * (72284755325473329424076953764309896946009587449535 : Int) * (412576681267718400920589954144524635429311930130139959989411090368705203197 : Int) = (2402685751154168789093298904810248986552684906630517149612723500779588935 : Int) * 841247554030100116102009 * 490434330883006966366288354603699210083210228404133 := rfl
  have hBridge23 : ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH3) = N3.frac (2402685751154168789093298904810248986552684906630517149612723500779588935) (412576681267718400920589954144524635429311930130139959989411090368705203197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (412576681267718400920589954144524635429311930130139959989411090368705203197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2062883406338592004602949770722623177146559650650699799947055451843526015985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 412576681267718400920589954144524635429311930130139959989411090368705203197 + (2402685751154168789093298904810248986552684906630517149612723500779588935 : Int) * 5) * (2062883406338592004602949770722623177146559650650699799947055451843526015985 : Int) = (424590110023489244866056448668575880362075354663292545737474707872603147872 : Int) * 5 * 412576681267718400920589954144524635429311930130139959989411090368705203197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH3)) = N3.frac (424590110023489244866056448668575880362075354663292545737474707872603147872) (2062883406338592004602949770722623177146559650650699799947055451843526015985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2062883406338592004602949770722623177146559650650699799947055451843526015985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2062883406338592004602949770722623177146559650650699799947055451843526015985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (424590110023489244866056448668575880362075354663292545737474707872603147872 : Int) * 2062883406338592004602949770722623177146559650650699799947055451843526015985 = (424590110023489244866056448668575880362075354663292545737474707872603147872 : Int) * 2062883406338592004602949770722623177146559650650699799947055451843526015985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH3)) = q11EdgeS000G036082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 2 3 q11EdgeS000G036082P08LogH3 q11EdgeS000G036082P08LogH2 q11EdgeS000G036082P08LogH3_exact hBridge32
theorem q11EdgeS000G036082P08LogH1_exact : hsum (q11EdgeS000G036082P08LogY ^ 2) 1 5 = q11EdgeS000G036082P08LogH1 := by
  have hBridge1 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt2 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge6 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge8 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogH1 = N3.frac (592578232280213290360907943879252045144937245971325671668936384140500373574689673337642272586274307) (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P08LogH2 = N3.frac (424590110023489244866056448668575880362075354663292545737474707872603147872) (2062883406338592004602949770722623177146559650650699799947055451843526015985) := rfl
  have hInt19 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2062883406338592004602949770722623177146559650650699799947055451843526015985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33239176647077288958841 : Int) * (424590110023489244866056448668575880362075354663292545737474707872603147872 : Int) * (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 : Int) = (14113025669672740456945389273357940452697689223645745916670160397653223396533714268551406044736352 : Int) * 841247554030100116102009 * 2062883406338592004602949770722623177146559650650699799947055451843526015985 := rfl
  have hBridge23 : ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH2) = N3.frac (14113025669672740456945389273357940452697689223645745916670160397653223396533714268551406044736352) (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 + (14113025669672740456945389273357940452697689223645745916670160397653223396533714268551406044736352 : Int) * 3) * (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 : Int) = (592578232280213290360907943879252045144937245971325671668936384140500373574689673337642272586274307 : Int) * 3 * 1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH2)) = N3.frac (592578232280213290360907943879252045144937245971325671668936384140500373574689673337642272586274307) (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592578232280213290360907943879252045144937245971325671668936384140500373574689673337642272586274307 : Int) * 1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 = (592578232280213290360907943879252045144937245971325671668936384140500373574689673337642272586274307 : Int) * 1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH2)) = q11EdgeS000G036082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 1 4 q11EdgeS000G036082P08LogH2 q11EdgeS000G036082P08LogH1 q11EdgeS000G036082P08LogH2_exact hBridge32
theorem q11EdgeS000G036082P08LogH0_exact : hsum (q11EdgeS000G036082P08LogY ^ 2) 0 6 = q11EdgeS000G036082P08LogH0 := by
  have hBridge1 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt2 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge6 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge8 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P08LogH0 = N3.frac (1479594132997876021229168085289728053354359000177087073418373057820282084968737513616249432262402565110767725293350834552972) (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P08LogH1 = N3.frac (592578232280213290360907943879252045144937245971325671668936384140500373574689673337642272586274307) (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865) := rfl
  have hInt19 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33239176647077288958841 : Int) * (592578232280213290360907943879252045144937245971325671668936384140500373574689673337642272586274307 : Int) * (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 : Int) = (19696812539974806915748099472485426562918461285761655226053105457955368288190683398810976887191638006672410886535258798187 : Int) * 841247554030100116102009 * 1735395619831621649711887663817682314076718670243039777256798671228541450534467877207272599624613865 := rfl
  have hBridge23 : ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH1) = N3.frac (19696812539974806915748099472485426562918461285761655226053105457955368288190683398810976887191638006672410886535258798187) (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 + (19696812539974806915748099472485426562918461285761655226053105457955368288190683398810976887191638006672410886535258798187 : Int) * 1) * (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 : Int) = (1479594132997876021229168085289728053354359000177087073418373057820282084968737513616249432262402565110767725293350834552972 : Int) * 1 * 1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH1)) = N3.frac (1479594132997876021229168085289728053354359000177087073418373057820282084968737513616249432262402565110767725293350834552972) (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1479594132997876021229168085289728053354359000177087073418373057820282084968737513616249432262402565110767725293350834552972 : Int) * 1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 = (1479594132997876021229168085289728053354359000177087073418373057820282084968737513616249432262402565110767725293350834552972 : Int) * 1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P08LogY ^ 2) * q11EdgeS000G036082P08LogH1)) = q11EdgeS000G036082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 0 5 q11EdgeS000G036082P08LogH1 q11EdgeS000G036082P08LogH0 q11EdgeS000G036082P08LogH1_exact hBridge32
theorem q11EdgeS000G036082P08LogP0_exact : (q11EdgeS000G036082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P08LogP0 := by
  have hBridge1 : q11EdgeS000G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P08LogP1_exact : (q11EdgeS000G036082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P08LogP1 := by
  have hBridge1 : q11EdgeS000G036082P08LogP1 = N3.frac (33239176647077288958841) (841247554030100116102009) := rfl
  have hBridge2 : q11EdgeS000G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt4 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge8 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge10 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33239176647077288958841 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 1 * 841247554030100116102009 := rfl
  have hBridge15 : (q11EdgeS000G036082P08LogP0 * (q11EdgeS000G036082P08LogY ^ 2)) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33239176647077288958841 : Int) * 841247554030100116102009 = (33239176647077288958841 : Int) * 841247554030100116102009 := rfl
  have hBridge19 : (q11EdgeS000G036082P08LogP0 * (q11EdgeS000G036082P08LogY ^ 2)) = q11EdgeS000G036082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 0 q11EdgeS000G036082P08LogP0 q11EdgeS000G036082P08LogP1 q11EdgeS000G036082P08LogP0_exact hBridge19
theorem q11EdgeS000G036082P08LogP2_exact : (q11EdgeS000G036082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P08LogP2 := by
  have hBridge1 : q11EdgeS000G036082P08LogP2 = N3.frac (1104842864175608205320563396355412725792063281) (707697447161626214092768188461326421476493836081) := rfl
  have hBridge2 : q11EdgeS000G036082P08LogP1 = N3.frac (33239176647077288958841) (841247554030100116102009) := rfl
  have hBridge3 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt4 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge8 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge10 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge9.trans hBridge8
  have hInt11 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707697447161626214092768188461326421476493836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33239176647077288958841 : Int) * (33239176647077288958841 : Int) * (707697447161626214092768188461326421476493836081 : Int) = (1104842864175608205320563396355412725792063281 : Int) * 841247554030100116102009 * 841247554030100116102009 := rfl
  have hBridge15 : (q11EdgeS000G036082P08LogP1 * (q11EdgeS000G036082P08LogY ^ 2)) = N3.frac (1104842864175608205320563396355412725792063281) (707697447161626214092768188461326421476493836081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707697447161626214092768188461326421476493836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707697447161626214092768188461326421476493836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1104842864175608205320563396355412725792063281 : Int) * 707697447161626214092768188461326421476493836081 = (1104842864175608205320563396355412725792063281 : Int) * 707697447161626214092768188461326421476493836081 := rfl
  have hBridge19 : (q11EdgeS000G036082P08LogP1 * (q11EdgeS000G036082P08LogY ^ 2)) = q11EdgeS000G036082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 1 q11EdgeS000G036082P08LogP1 q11EdgeS000G036082P08LogP2 q11EdgeS000G036082P08LogP1_exact hBridge19
theorem q11EdgeS000G036082P08LogP3_exact : (q11EdgeS000G036082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P08LogP3 := by
  have hBridge1 : q11EdgeS000G036082P08LogP3 = N3.frac (36724067129595861319967893128997002488746009051332709205049676417321) (595348746418064070592481896312445361369858485036276998541718745120786729) := rfl
  have hBridge2 : q11EdgeS000G036082P08LogP2 = N3.frac (1104842864175608205320563396355412725792063281) (707697447161626214092768188461326421476493836081) := rfl
  have hBridge3 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt4 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge8 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge10 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge9.trans hBridge8
  have hInt11 : (707697447161626214092768188461326421476493836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595348746418064070592481896312445361369858485036276998541718745120786729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1104842864175608205320563396355412725792063281 : Int) * (33239176647077288958841 : Int) * (595348746418064070592481896312445361369858485036276998541718745120786729 : Int) = (36724067129595861319967893128997002488746009051332709205049676417321 : Int) * 707697447161626214092768188461326421476493836081 * 841247554030100116102009 := rfl
  have hBridge15 : (q11EdgeS000G036082P08LogP2 * (q11EdgeS000G036082P08LogY ^ 2)) = N3.frac (36724067129595861319967893128997002488746009051332709205049676417321) (595348746418064070592481896312445361369858485036276998541718745120786729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595348746418064070592481896312445361369858485036276998541718745120786729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595348746418064070592481896312445361369858485036276998541718745120786729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36724067129595861319967893128997002488746009051332709205049676417321 : Int) * 595348746418064070592481896312445361369858485036276998541718745120786729 = (36724067129595861319967893128997002488746009051332709205049676417321 : Int) * 595348746418064070592481896312445361369858485036276998541718745120786729 := rfl
  have hBridge19 : (q11EdgeS000G036082P08LogP2 * (q11EdgeS000G036082P08LogY ^ 2)) = q11EdgeS000G036082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 2 q11EdgeS000G036082P08LogP2 q11EdgeS000G036082P08LogP3 q11EdgeS000G036082P08LogP2_exact hBridge19
theorem q11EdgeS000G036082P08LogP4_exact : (q11EdgeS000G036082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P08LogP4 := by
  have hBridge1 : q11EdgeS000G036082P08LogP4 = N3.frac (1220677754519761441047380843621671866080415760402473876895000606063468915772665691108484961) (500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561) := rfl
  have hBridge2 : q11EdgeS000G036082P08LogP3 = N3.frac (36724067129595861319967893128997002488746009051332709205049676417321) (595348746418064070592481896312445361369858485036276998541718745120786729) := rfl
  have hBridge3 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt4 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge8 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge10 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge9.trans hBridge8
  have hInt11 : (595348746418064070592481896312445361369858485036276998541718745120786729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36724067129595861319967893128997002488746009051332709205049676417321 : Int) * (33239176647077288958841 : Int) * (500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561 : Int) = (1220677754519761441047380843621671866080415760402473876895000606063468915772665691108484961 : Int) * 595348746418064070592481896312445361369858485036276998541718745120786729 * 841247554030100116102009 := rfl
  have hBridge15 : (q11EdgeS000G036082P08LogP3 * (q11EdgeS000G036082P08LogY ^ 2)) = N3.frac (1220677754519761441047380843621671866080415760402473876895000606063468915772665691108484961) (500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1220677754519761441047380843621671866080415760402473876895000606063468915772665691108484961 : Int) * 500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561 = (1220677754519761441047380843621671866080415760402473876895000606063468915772665691108484961 : Int) * 500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561 := rfl
  have hBridge19 : (q11EdgeS000G036082P08LogP3 * (q11EdgeS000G036082P08LogY ^ 2)) = q11EdgeS000G036082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 3 q11EdgeS000G036082P08LogP3 q11EdgeS000G036082P08LogP4 q11EdgeS000G036082P08LogP3_exact hBridge19
theorem q11EdgeS000G036082P08LogP5_exact : (q11EdgeS000G036082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P08LogP5 := by
  have hBridge1 : q11EdgeS000G036082P08LogP5 = N3.frac (40574323511639998104000370701562884260070594221453753927617771537181617987681908904896105313534842280816596490201) (421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049) := rfl
  have hBridge2 : q11EdgeS000G036082P08LogP4 = N3.frac (1220677754519761441047380843621671866080415760402473876895000606063468915772665691108484961) (500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561) := rfl
  have hBridge3 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt4 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge8 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge10 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge9.trans hBridge8
  have hInt11 : (500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220677754519761441047380843621671866080415760402473876895000606063468915772665691108484961 : Int) * (33239176647077288958841 : Int) * (421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049 : Int) = (40574323511639998104000370701562884260070594221453753927617771537181617987681908904896105313534842280816596490201 : Int) * 500835676719082727189577969355752471595012603244744524460836557353114415738663168025186897438561 * 841247554030100116102009 := rfl
  have hBridge15 : (q11EdgeS000G036082P08LogP4 * (q11EdgeS000G036082P08LogY ^ 2)) = N3.frac (40574323511639998104000370701562884260070594221453753927617771537181617987681908904896105313534842280816596490201) (421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40574323511639998104000370701562884260070594221453753927617771537181617987681908904896105313534842280816596490201 : Int) * 421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049 = (40574323511639998104000370701562884260070594221453753927617771537181617987681908904896105313534842280816596490201 : Int) * 421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049 := rfl
  have hBridge19 : (q11EdgeS000G036082P08LogP4 * (q11EdgeS000G036082P08LogY ^ 2)) = q11EdgeS000G036082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 4 q11EdgeS000G036082P08LogP4 q11EdgeS000G036082P08LogP5 q11EdgeS000G036082P08LogP4_exact hBridge19
theorem q11EdgeS000G036082P08LogP6_exact : (q11EdgeS000G036082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P08LogP6 := by
  have hBridge1 : q11EdgeS000G036082P08LogP6 = N3.frac (1348657106539063204869505961500601431587904206073108606837893511647365120851349011509795700001250769028306225972372704026047850148817041) (354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441) := rfl
  have hBridge2 : q11EdgeS000G036082P08LogP5 = N3.frac (40574323511639998104000370701562884260070594221453753927617771537181617987681908904896105313534842280816596490201) (421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049) := rfl
  have hBridge3 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hInt4 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge8 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge10 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge9.trans hBridge8
  have hInt11 : (421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40574323511639998104000370701562884260070594221453753927617771537181617987681908904896105313534842280816596490201 : Int) * (33239176647077288958841 : Int) * (354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441 : Int) = (1348657106539063204869505961500601431587904206073108606837893511647365120851349011509795700001250769028306225972372704026047850148817041 : Int) * 421326788010938301389154397061253283345293084817121332811636349888117378551384366585119323340609214171456079193886169049 * 841247554030100116102009 := rfl
  have hBridge15 : (q11EdgeS000G036082P08LogP5 * (q11EdgeS000G036082P08LogY ^ 2)) = N3.frac (1348657106539063204869505961500601431587904206073108606837893511647365120851349011509795700001250769028306225972372704026047850148817041) (354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1348657106539063204869505961500601431587904206073108606837893511647365120851349011509795700001250769028306225972372704026047850148817041 : Int) * 354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441 = (1348657106539063204869505961500601431587904206073108606837893511647365120851349011509795700001250769028306225972372704026047850148817041 : Int) * 354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441 := rfl
  have hBridge19 : (q11EdgeS000G036082P08LogP5 * (q11EdgeS000G036082P08LogY ^ 2)) = q11EdgeS000G036082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08LogY ^ 2) 5 q11EdgeS000G036082P08LogP5 q11EdgeS000G036082P08LogP6 q11EdgeS000G036082P08LogP5_exact hBridge19
def q11EdgeS000G036082P08LogPositive : QI := ⟨((319113583767 : Rat) / 1099511627776), ((319113587233 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082P08LogPositive_exact : logPos q11EdgeS000G036082P08LogArgument q11EdgeS000G036082P08LogK = q11EdgeS000G036082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P08LogArgument q11EdgeS000G036082P08LogK q11EdgeS000G036082P08LogDown q11EdgeS000G036082P08LogUp q11EdgeS000G036082P08LogY q11EdgeS000G036082P08LogH0 q11EdgeS000G036082P08LogP6 q11EdgeS000G036082P08LogPositive
    q11EdgeS000G036082P08LogDown_exact q11EdgeS000G036082P08LogUp_exact q11EdgeS000G036082P08LogY_exact q11EdgeS000G036082P08LogH0_exact q11EdgeS000G036082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P08LogDown = N3.frac (367439669109) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082P08LogUp = N3.frac (734879338219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P08LogY = N3.frac (-182316144779) (917195482997) := rfl
  have hBridge7 : q11EdgeS000G036082P08LogH0 = N3.frac (1479594132997876021229168085289728053354359000177087073418373057820282084968737513616249432262402565110767725293350834552972) (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785) := rfl
  have hBridge8 : q11EdgeS000G036082P08LogP6 = N3.frac (1348657106539063204869505961500601431587904206073108606837893511647365120851349011509795700001250769028306225972372704026047850148817041) (354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367439669109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367439669108 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917195482997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917195482996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182316144779 : Int) * 1 < (0 : Int) * 917195482997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182316144778 rfl
  have hBridge16 : q11EdgeS000G036082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082P08LogY) = N3.frac (182316144779) (917195482997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182316144779) (917195482997))
  have hInt18 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182316144779 : Int) * (1479594132997876021229168085289728053354359000177087073418373057820282084968737513616249432262402565110767725293350834552972 : Int) * (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 : Int) = (-269753898165799745985909486175408279936891152067027493515833504848195486765780328221308615339328739579115702776423050998400118896733188 : Int) * 917195482997 * 1459897320457901214313419985817242626791440538891325418192319952362326716680546830217438455375210927104095314406815575754785 := rfl
  have hBridge22 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0) = N3.frac (-269753898165799745985909486175408279936891152067027493515833504848195486765780328221308615339328739579115702776423050998400118896733188) (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-269753898165799745985909486175408279936891152067027493515833504848195486765780328221308615339328739579115702776423050998400118896733188 : Int) * (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 : Int) = (-539507796331599491971818972350816559873782304134054987031667009696390973531560656442617230678657479158231405552846101996800237793466376 : Int) * 1 * 1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) = N3.frac (-539507796331599491971818972350816559873782304134054987031667009696390973531560656442617230678657479158231405552846101996800237793466376) (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325090886101893253946608316611211540208892953801134314281844981245013971906625335952657485516926167338923007373246846147835016107711112350256344673177444677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182316144779 : Int) * (1348657106539063204869505961500601431587904206073108606837893511647365120851349011509795700001250769028306225972372704026047850148817041 : Int) * (325090886101893253946608316611211540208892953801134314281844981245013971906625335952657485516926167338923007373246846147835016107711112350256344673177444677 : Int) = (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939 : Int) * 917195482997 * 354440129861560356524556715114988426468556778839413434636772215273681508691475294235320510621869393648974845152168908667958979507659643902519441 := rfl
  have hBridge32 : ((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) = N3.frac (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939) (325090886101893253946608316611211540208892953801134314281844981245013971906625335952657485516926167338923007373246846147835016107711112350256344673177444677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917195482997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182316144779 : Int) * (-182316144779 : Int) * (841247554030100116102009 : Int) = (33239176647077288958841 : Int) * 917195482997 * 917195482997 := rfl
  have hBridge37 : (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) = N3.frac (33239176647077288958841) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082P08LogY ^ 2) = (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogY) := pow_two q11EdgeS000G036082P08LogY
  have hBridge39 : (q11EdgeS000G036082P08LogY ^ 2) = N3.frac (33239176647077288958841) (841247554030100116102009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841247554030100116102009 - (33239176647077288958841 : Int) * 1) * (841247554030100116102009 : Int) = (808008377383022827143168 : Int) * 1 * 841247554030100116102009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2)) = N3.frac (808008377383022827143168) (841247554030100116102009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325090886101893253946608316611211540208892953801134314281844981245013971906625335952657485516926167338923007373246846147835016107711112350256344673177444677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841247554030100116102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312245971025790602229331143282990460761542595552139159216996023222751031997433064113342840448483083234048189964592805004644747645171768849892396580212834304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808008377383022827143168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939 : Int) * 841247554030100116102009 * (312245971025790602229331143282990460761542595552139159216996023222751031997433064113342840448483083234048189964592805004644747645171768849892396580212834304 : Int) = (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939 : Int) * 325090886101893253946608316611211540208892953801134314281844981245013971906625335952657485516926167338923007373246846147835016107711112350256344673177444677 * (808008377383022827143168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))) = N3.frac (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939) (312245971025790602229331143282990460761542595552139159216996023222751031997433064113342840448483083234048189964592805004644747645171768849892396580212834304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312245971025790602229331143282990460761542595552139159216996023222751031997433064113342840448483083234048189964592805004644747645171768849892396580212834304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939 : Int) * (156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152 : Int) = (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939 : Int) * 1 * 312245971025790602229331143282990460761542595552139159216996023222751031997433064113342840448483083234048189964592805004644747645171768849892396580212834304 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2)))) = N3.frac (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939) (156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G036082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G036082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G036082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734879338219 : Int) * 549755813888 - (367439669109 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G036082P08LogUp - q11EdgeS000G036082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734879338218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367439669109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734879338218 : Int) = (1 : Int) * 1099511627776 * (367439669109 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082P08LogUp - q11EdgeS000G036082P08LogDown) / q11EdgeS000G036082P08LogDown) = N3.frac (1) (734879338218) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-539507796331599491971818972350816559873782304134054987031667009696390973531560656442617230678657479158231405552846101996800237793466376 : Int) * 156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152 - (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939 : Int) * 1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645) * (60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520 : Int) = (-24218156711297115182744166973538120669083032494409384792028076972563624856171236796121231767491543851127169217639236637111545298770934264576967366842828453691 : Int) * 1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 * 156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) = N3.frac (-24218156711297115182744166973538120669083032494409384792028076972563624856171236796121231767491543851127169217639236637111545298770934264576967366842828453691) (60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24218156711297115182744166973538120669083032494409384792028076972563624856171236796121231767491543851127169217639236637111545298770934264576967366842828453691 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520) * (5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 : Int) = (1663692767316412196632658026285195052806100491145929805100021920309959439921044216790672287366149243733085839969651368304189219060240223994445255470779208748569831388765109 : Int) * 60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) + ((q11EdgeS000G036082P08LogK : Rat) * L2.lo)) = N3.frac (1663692767316412196632658026285195052806100491145929805100021920309959439921044216790672287366149243733085839969651368304189219060240223994445255470779208748569831388765109) (5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20035783140821563643048748360658554565532316547928929383090578156793191219835288280606165595444331174184758856061371654464704640565188501201428780563656867840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-539507796331599491971818972350816559873782304134054987031667009696390973531560656442617230678657479158231405552846101996800237793466376 : Int) * 156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152 + (245881964293003074878020586679147250696955007099607919822848382852885742167009378119878450218139685687249767043526191961360656034913424342538378939 : Int) * 1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645) * (20035783140821563643048748360658554565532316547928929383090578156793191219835288280606165595444331174184758856061371654464704640565188501201428780563656867840 : Int) = (-8072718840656000892377266439154089642046549819251343108443326236323456686483071775841336871728379061053203746152305337865459162841076372564543541029425556887 : Int) * 1339011227963410793467110053630558740850712317453835179832407909342924284052531326495360818609988217145992860394083784553112670908890645 * 156122985512895301114665571641495230380771297776069579608498011611375515998716532056671420224241541617024094982296402502322373822585884424946198290106417152 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) = N3.frac (-8072718840656000892377266439154089642046549819251343108443326236323456686483071775841336871728379061053203746152305337865459162841076372564543541029425556887) (20035783140821563643048748360658554565532316547928929383090578156793191219835288280606165595444331174184758856061371654464704640565188501201428780563656867840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20035783140821563643048748360658554565532316547928929383090578156793191219835288280606165595444331174184758856061371654464704640565188501201428780563656867840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734879338218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8072718840656000892377266439154089642046549819251343108443326236323456686483071775841336871728379061053203746152305337865459162841076372564543541029425556887 : Int) * 734879338218 + (1 : Int) * 20035783140821563643048748360658554565532316547928929383090578156793191219835288280606165595444331174184758856061371654464704640565188501201428780563656867840) * (60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520 : Int) = (-24218156521886210542972444294634825041595989996660187567153714288175284253489256676515870719813573478105037904105450971209290078368000262275932547839702862021 : Int) * 20035783140821563643048748360658554565532316547928929383090578156793191219835288280606165595444331174184758856061371654464704640565188501201428780563656867840 * 734879338218 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) + ((q11EdgeS000G036082P08LogUp - q11EdgeS000G036082P08LogDown) / q11EdgeS000G036082P08LogDown)) = N3.frac (-24218156521886210542972444294634825041595989996660187567153714288175284253489256676515870719813573478105037904105450971209290078368000262275932547839702862021) (60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24218156521886210542972444294634825041595989996660187567153714288175284253489256676515870719813573478105037904105450971209290078368000262275932547839702862021 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520) * (5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 : Int) = (1663692785380043696860760713007546157391384604346229343576103733553074616201185270379133268862719472106036375774411219705023254644796624032633134358415503797627247002100811 : Int) * 60107349422464690929146245081975663696596949643786788149271734470379573659505864841818496786332993522554276568184114963394113921695565503604286341690970603520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) + ((q11EdgeS000G036082P08LogUp - q11EdgeS000G036082P08LogDown) / q11EdgeS000G036082P08LogDown)) + ((q11EdgeS000G036082P08LogK : Rat) * L2.hi)) = N3.frac (1663692785380043696860760713007546157391384604346229343576103733553074616201185270379133268862719472106036375774411219705023254644796624032633134358415503797627247002100811) (5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319113583767 : Int) * 5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 ≤ (1663692767316412196632658026285195052806100491145929805100021920309959439921044216790672287366149243733085839969651368304189219060240223994445255470779208748569831388765109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3971477911869687750233884256293080991480702078166547712382238005383162373352623519381985136807747419827630319541985903361539141459328036957916518144131222266983675104067584 rfl
  have hInt115 : (1663692767316412196632658026285195052806100491145929805100021920309959439921044216790672287366149243733085839969651368304189219060240223994445255470779208748569831388765109 : Int) * 1099511627776 < ((319113583767 : Int)+1) * 5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1760805625276374235654238786955635715424372007430184250705962990098288056516633915636410934276560586702585570215562902198965192198467440299267161597820777733016324895932415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) + ((q11EdgeS000G036082P08LogK : Rat) * L2.lo))) = N3.frac (319113583767) 1099511627776 := root129_rdn_cert (319113583767 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319113587233 : Int)-1) * 5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 < (1663692785380043696860760713007546157391384604346229343576103733553074616201185270379133268862719472106036375774411219705023254644796624032633134358415503797627247002100811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2781896062395007026058784563847044285692989766108552533252989758984497290307990956596147189123408423252446652138278945812738110064582617874193182727380037769478794259726335 rfl
  have hInt119 : (1663692785380043696860760713007546157391384604346229343576103733553074616201185270379133268862719472106036375774411219705023254644796624032633134358415503797627247002100811 : Int) * 1099511627776 ≤ (319113587233 : Int) * 5732283537146061985888123043248716706905074085596731963088200995481450429869257435018396071084308006530215889757548805560504333657795477257183679741952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2950387474751054959829338479401672421212084319488179429835211236496953139561266478422248881960899583277769237619269859747766223593212859382990497014571962230521205740273664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) + ((q11EdgeS000G036082P08LogUp - q11EdgeS000G036082P08LogDown) / q11EdgeS000G036082P08LogDown)) + ((q11EdgeS000G036082P08LogK : Rat) * L2.hi))) = N3.frac (319113587233) 1099511627776 := root129_rup_cert (319113587233 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082P08LogPositive.lo = N3.frac (319113583767) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G036082P08LogPositive.hi = N3.frac (319113587233) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319113583767 : Int) * 1099511627776 = (319113583767 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) + ((q11EdgeS000G036082P08LogK : Rat) * L2.lo))) = q11EdgeS000G036082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319113587233 : Int) * 1099511627776 = (319113587233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082P08LogY * q11EdgeS000G036082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P08LogY) * q11EdgeS000G036082P08LogP6) / ((1 : Rat) - (q11EdgeS000G036082P08LogY ^ 2))))) + ((q11EdgeS000G036082P08LogUp - q11EdgeS000G036082P08LogDown) / q11EdgeS000G036082P08LogDown)) + ((q11EdgeS000G036082P08LogK : Rat) * L2.hi))) = q11EdgeS000G036082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082P08LogValue : QI := ⟨((319113583767 : Rat) / 1099511627776), ((319113587233 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082P08LogValue_exact : logI q11EdgeS000G036082P08LogArgument = q11EdgeS000G036082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P08LogArgument q11EdgeS000G036082P08LogK q11EdgeS000G036082P08LogPositive q11EdgeS000G036082P08LogValue q11EdgeS000G036082P08LogK_exact q11EdgeS000G036082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P08LogArgument = N3.frac (53553396993951495417262973604196068230401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (53553396993951495417262973604196068230401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53553396993951495417262973604196068230400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P08LogPositive.lo = N3.frac (319113583767) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082P08LogPositive.hi = N3.frac (319113587233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082P08LogValue.lo = N3.frac (319113583767) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082P08LogValue.hi = N3.frac (319113587233) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319113583767 : Int) * 1099511627776 = (319113583767 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082P08LogPositive.lo = q11EdgeS000G036082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319113587233 : Int) * 1099511627776 = (319113587233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082P08LogPositive.hi = q11EdgeS000G036082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P08AtanMagnitude : Rat := ((231060409981576813951 : Rat) / 12825128970000000000)
def q11EdgeS000G036082P08AtanReduced : Rat := ((12825128970000000000 : Rat) / 231060409981576813951)
def q11EdgeS000G036082P08AtanRatio : Rat := ((12825128970000000000 : Rat) / 231060409981576813951)
def q11EdgeS000G036082P08AtanDown : Rat := ((30514484137 : Rat) / 549755813888)
def q11EdgeS000G036082P08AtanUp : Rat := ((61028968275 : Rat) / 1099511627776)
def q11EdgeS000G036082P08AtanIndex : Nat := 0
theorem q11EdgeS000G036082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P08AtanArgument = q11EdgeS000G036082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P08AtanArgument = N3.frac (231060409981576813951) (12825128970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (0 : Int) * 12825128970000000000 ≤ (231060409981576813951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231060409981576813951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P08AtanMagnitude = N3.frac (231060409981576813951) (12825128970000000000) := rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (231060409981576813951 : Int) * 12825128970000000000 = (231060409981576813951 : Int) * 12825128970000000000 := rfl
  have hBridge11 : q11EdgeS000G036082P08AtanArgument = q11EdgeS000G036082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P08AtanMagnitude = q11EdgeS000G036082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P08AtanMagnitude = N3.frac (231060409981576813951) (12825128970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (1 : Int) * 12825128970000000000 < (231060409981576813951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218235281011576813950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12825128970000000000 * (231060409981576813951 : Int) = (12825128970000000000 : Int) * 1 * (231060409981576813951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P08AtanMagnitude) = N3.frac (12825128970000000000) (231060409981576813951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P08AtanReduced = N3.frac (12825128970000000000) (231060409981576813951) := rfl
  have hInt14 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12825128970000000000 : Int) * 231060409981576813951 = (12825128970000000000 : Int) * 231060409981576813951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P08AtanMagnitude) = q11EdgeS000G036082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P08AtanIndex_exact : atIdx q11EdgeS000G036082P08AtanReduced = q11EdgeS000G036082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P08AtanReduced = N3.frac (12825128970000000000) (231060409981576813951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (231060409981576813951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231060409981576813950 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12825128970000000000 : Int) * 8 < (1 : Int) * 231060409981576813951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128459378221576813950 rfl
  have hBridge13 : q11EdgeS000G036082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P08AtanIndex]
theorem q11EdgeS000G036082P08AtanRatio_exact : (q11EdgeS000G036082P08AtanReduced - (q11EdgeS000G036082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P08AtanReduced * ((q11EdgeS000G036082P08AtanIndex : Rat) / 4)) = q11EdgeS000G036082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P08AtanReduced = N3.frac (12825128970000000000) (231060409981576813951) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12825128970000000000 : Int) * 1 - (0 : Int) * 231060409981576813951) * (231060409981576813951 : Int) = (12825128970000000000 : Int) * 231060409981576813951 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P08AtanReduced - ((q11EdgeS000G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (12825128970000000000) (231060409981576813951) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825128970000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231060409981576813951 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P08AtanReduced * ((q11EdgeS000G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P08AtanReduced * ((q11EdgeS000G036082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12825128970000000000 : Int) * 1 * (231060409981576813951 : Int) = (12825128970000000000 : Int) * 231060409981576813951 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P08AtanReduced - ((q11EdgeS000G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P08AtanReduced * ((q11EdgeS000G036082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12825128970000000000) (231060409981576813951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P08AtanRatio = N3.frac (12825128970000000000) (231060409981576813951) := rfl
  have hInt35 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (231060409981576813951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12825128970000000000 : Int) * 231060409981576813951 = (12825128970000000000 : Int) * 231060409981576813951 := rfl
  have hBridge38 : ((q11EdgeS000G036082P08AtanReduced - ((q11EdgeS000G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P08AtanReduced * ((q11EdgeS000G036082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P08AtanDown_exact : rdn q11EdgeS000G036082P08AtanRatio = q11EdgeS000G036082P08AtanDown := by
  have hBridge1 : q11EdgeS000G036082P08AtanRatio = N3.frac (12825128970000000000) (231060409981576813951) := rfl
  have hInt2 : 0 < (231060409981576813951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61028968274 : Int) * 231060409981576813951 ≤ (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98749967610420409426 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 < ((61028968274 : Int)+1) * 231060409981576813951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132310442371156404524 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P08AtanRatio) = N3.frac (61028968274) 1099511627776 := root129_rdn_cert (61028968274 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61028968274 : Int) * 549755813888 = (30514484137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P08AtanRatio) = q11EdgeS000G036082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P08AtanUp_exact : rup q11EdgeS000G036082P08AtanRatio = q11EdgeS000G036082P08AtanUp := by
  have hBridge1 : q11EdgeS000G036082P08AtanRatio = N3.frac (12825128970000000000) (231060409981576813951) := rfl
  have hInt2 : 0 < (231060409981576813951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61028968275 : Int)-1) * 231060409981576813951 < (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98749967610420409425 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 ≤ (61028968275 : Int) * 231060409981576813951 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132310442371156404525 rfl
  have hBridge5 : (rup q11EdgeS000G036082P08AtanRatio) = N3.frac (61028968275) 1099511627776 := root129_rup_cert (61028968275 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P08AtanUp = N3.frac (61028968275) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61028968275 : Int) * 1099511627776 = (61028968275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P08AtanRatio) = q11EdgeS000G036082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P08AtanH0 : Rat := ((8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G036082P08AtanH1 : Rat := ((9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G036082P08AtanH2 : Rat := ((19089640098713277860453662712970324752135100992253351954521942276780336437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G036082P08AtanH3 : Rat := ((9021426823886718728590683595344743700045128469535 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G036082P08AtanH4 : Rat := ((3316165800260905208729063 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G036082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P08AtanP1 : Rat := ((931133742147224634769 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G036082P08AtanP2 : Rat := ((867010045765094214195759644278865443683361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G036082P08AtanP3 : Rat := ((807302308392488665975467168963814640788843516398839961307378609 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G036082P08AtanP4 : Rat := ((751706419457590763743579572586633180136949717944042634382987531847685785454828256321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G036082P08AtanP5 : Rat := ((699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G036082P08AtanP6 : Rat := ((651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G036082P08AtanH6_exact : hsum (-q11EdgeS000G036082P08AtanDown ^ 2) 6 0 = q11EdgeS000G036082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge8 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (-931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P08AtanH5_exact : hsum (-q11EdgeS000G036082P08AtanDown ^ 2) 5 1 = q11EdgeS000G036082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge8 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (-931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-931133742147224634769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH6)) = q11EdgeS000G036082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P08AtanDown ^ 2) 5 0 q11EdgeS000G036082P08AtanH6 q11EdgeS000G036082P08AtanH5 q11EdgeS000G036082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_73168fff080b6322 : q11EdgeS000G036082P08AtanH4 = N3.frac (3316165800260905208729063) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanH4_exact : hsum (-q11EdgeS000G036082P08AtanDown ^ 2) 4 2 = q11EdgeS000G036082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge8 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (-931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P08AtanH4 = N3.frac (3316165800260905208729063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73168fff080b6322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-931133742147224634769 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-931133742147224634769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH5) = N3.frac (-931133742147224634769) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-931133742147224634769 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316165800260905208729063 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH5)) = N3.frac (3316165800260905208729063) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316165800260905208729063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316165800260905208729063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH5)) = q11EdgeS000G036082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P08AtanDown ^ 2) 4 1 q11EdgeS000G036082P08AtanH5 q11EdgeS000G036082P08AtanH4 q11EdgeS000G036082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87e0af98443d7925 : q11EdgeS000G036082P08AtanH3 = N3.frac (9021426823886718728590683595344743700045128469535) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanH3_exact : hsum (-q11EdgeS000G036082P08AtanDown ^ 2) 3 3 = q11EdgeS000G036082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge8 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (-931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P08AtanH3 = N3.frac (9021426823886718728590683595344743700045128469535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_87e0af98443d7925
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P08AtanH4 = N3.frac (3316165800260905208729063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73168fff080b6322
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-931133742147224634769 : Int) * (3316165800260905208729063 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3087793871177582542088043869608212010850591447 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH4) = N3.frac (-3087793871177582542088043869608212010850591447) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3087793871177582542088043869608212010850591447 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9021426823886718728590683595344743700045128469535 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH4)) = N3.frac (9021426823886718728590683595344743700045128469535) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9021426823886718728590683595344743700045128469535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9021426823886718728590683595344743700045128469535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH4)) = q11EdgeS000G036082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P08AtanDown ^ 2) 3 2 q11EdgeS000G036082P08AtanH4 q11EdgeS000G036082P08AtanH3 q11EdgeS000G036082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e97a096594cb10c5 : q11EdgeS000G036082P08AtanH2 = N3.frac (19089640098713277860453662712970324752135100992253351954521942276780336437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanH2_exact : hsum (-q11EdgeS000G036082P08AtanDown ^ 2) 2 4 = q11EdgeS000G036082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge8 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (-931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P08AtanH2 = N3.frac (19089640098713277860453662712970324752135100992253351954521942276780336437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e97a096594cb10c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P08AtanH3 = N3.frac (9021426823886718728590683595344743700045128469535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_87e0af98443d7925
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-931133742147224634769 : Int) * (9021426823886718728590683595344743700045128469535 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8400154918032991663096107452317960411874615720591915277714974318262415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH3) = N3.frac (-8400154918032991663096107452317960411874615720591915277714974318262415) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8400154918032991663096107452317960411874615720591915277714974318262415 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19089640098713277860453662712970324752135100992253351954521942276780336437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH3)) = N3.frac (19089640098713277860453662712970324752135100992253351954521942276780336437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19089640098713277860453662712970324752135100992253351954521942276780336437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19089640098713277860453662712970324752135100992253351954521942276780336437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH3)) = q11EdgeS000G036082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P08AtanDown ^ 2) 2 3 q11EdgeS000G036082P08AtanH3 q11EdgeS000G036082P08AtanH2 q11EdgeS000G036082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e7fc03522b84a936 : q11EdgeS000G036082P08AtanH1 = N3.frac (9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanH1_exact : hsum (-q11EdgeS000G036082P08AtanDown ^ 2) 1 5 = q11EdgeS000G036082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge8 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (-931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P08AtanH1 = N3.frac (9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7fc03522b84a936
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P08AtanH2 = N3.frac (19089640098713277860453662712970324752135100992253351954521942276780336437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e97a096594cb10c5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-931133742147224634769 : Int) * (19089640098713277860453662712970324752135100992253351954521942276780336437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-17775008021358609090694692219390034662976148817233187313986459173106979628298242595178267778053 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH2) = N3.frac (-17775008021358609090694692219390034662976148817233187313986459173106979628298242595178267778053) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-17775008021358609090694692219390034662976148817233187313986459173106979628298242595178267778053 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH2)) = N3.frac (9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH2)) = q11EdgeS000G036082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P08AtanDown ^ 2) 1 4 q11EdgeS000G036082P08AtanH2 q11EdgeS000G036082P08AtanH1 q11EdgeS000G036082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d27a0c0bc54cfe3b : q11EdgeS000G036082P08AtanH0 = N3.frac (8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanH0_exact : hsum (-q11EdgeS000G036082P08AtanDown ^ 2) 0 6 = q11EdgeS000G036082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge8 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (-931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P08AtanH0 = N3.frac (8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d27a0c0bc54cfe3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P08AtanH1 = N3.frac (9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7fc03522b84a936
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-931133742147224634769 : Int) * (9619197751699934926714969646162768919892194645409071302095517669868548423796076113953732710392827 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-8956759598994530145233414322514633152581752253328984657789219794422313995255825154836125487908038417320466405592401963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH1) = N3.frac (-8956759598994530145233414322514633152581752253328984657789219794422313995255825154836125487908038417320466405592401963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-8956759598994530145233414322514633152581752253328984657789219794422313995255825154836125487908038417320466405592401963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH1)) = N3.frac (8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P08AtanDown ^ 2)) * q11EdgeS000G036082P08AtanH1)) = q11EdgeS000G036082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P08AtanDown ^ 2) 0 5 q11EdgeS000G036082P08AtanH1 q11EdgeS000G036082P08AtanH0 q11EdgeS000G036082P08AtanH1_exact hBridge33
theorem q11EdgeS000G036082P08AtanP0_exact : (q11EdgeS000G036082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35e22da351dced2b : q11EdgeS000G036082P08AtanP1 = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanP1_exact : (q11EdgeS000G036082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P08AtanP1 = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_35e22da351dced2b
  have hBridge2 : q11EdgeS000G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge10 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (931133742147224634769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P08AtanP0 * (q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (931133742147224634769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (931133742147224634769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P08AtanP0 * (q11EdgeS000G036082P08AtanDown ^ 2)) = q11EdgeS000G036082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08AtanDown ^ 2) 0 q11EdgeS000G036082P08AtanP0 q11EdgeS000G036082P08AtanP1 q11EdgeS000G036082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_44628beb5810f68c : q11EdgeS000G036082P08AtanP2 = N3.frac (867010045765094214195759644278865443683361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanP2_exact : (q11EdgeS000G036082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P08AtanP2 = N3.frac (867010045765094214195759644278865443683361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_44628beb5810f68c
  have hBridge2 : q11EdgeS000G036082P08AtanP1 = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_35e22da351dced2b
  have hBridge3 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge10 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (931133742147224634769 : Int) * (931133742147224634769 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (867010045765094214195759644278865443683361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P08AtanP1 * (q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (867010045765094214195759644278865443683361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (867010045765094214195759644278865443683361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (867010045765094214195759644278865443683361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P08AtanP1 * (q11EdgeS000G036082P08AtanDown ^ 2)) = q11EdgeS000G036082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08AtanDown ^ 2) 1 q11EdgeS000G036082P08AtanP1 q11EdgeS000G036082P08AtanP2 q11EdgeS000G036082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_255da81ca60a5159 : q11EdgeS000G036082P08AtanP3 = N3.frac (807302308392488665975467168963814640788843516398839961307378609) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanP3_exact : (q11EdgeS000G036082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P08AtanP3 = N3.frac (807302308392488665975467168963814640788843516398839961307378609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_255da81ca60a5159
  have hBridge2 : q11EdgeS000G036082P08AtanP2 = N3.frac (867010045765094214195759644278865443683361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_44628beb5810f68c
  have hBridge3 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge10 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (867010045765094214195759644278865443683361 : Int) * (931133742147224634769 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (807302308392488665975467168963814640788843516398839961307378609 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P08AtanP2 * (q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (807302308392488665975467168963814640788843516398839961307378609) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (807302308392488665975467168963814640788843516398839961307378609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (807302308392488665975467168963814640788843516398839961307378609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P08AtanP2 * (q11EdgeS000G036082P08AtanDown ^ 2)) = q11EdgeS000G036082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08AtanDown ^ 2) 2 q11EdgeS000G036082P08AtanP2 q11EdgeS000G036082P08AtanP3 q11EdgeS000G036082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_403119a7ed8f3e43 : q11EdgeS000G036082P08AtanP4 = N3.frac (751706419457590763743579572586633180136949717944042634382987531847685785454828256321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanP4_exact : (q11EdgeS000G036082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P08AtanP4 = N3.frac (751706419457590763743579572586633180136949717944042634382987531847685785454828256321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_403119a7ed8f3e43
  have hBridge2 : q11EdgeS000G036082P08AtanP3 = N3.frac (807302308392488665975467168963814640788843516398839961307378609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_255da81ca60a5159
  have hBridge3 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge10 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (807302308392488665975467168963814640788843516398839961307378609 : Int) * (931133742147224634769 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (751706419457590763743579572586633180136949717944042634382987531847685785454828256321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P08AtanP3 * (q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (751706419457590763743579572586633180136949717944042634382987531847685785454828256321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (751706419457590763743579572586633180136949717944042634382987531847685785454828256321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (751706419457590763743579572586633180136949717944042634382987531847685785454828256321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P08AtanP3 * (q11EdgeS000G036082P08AtanDown ^ 2)) = q11EdgeS000G036082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08AtanDown ^ 2) 3 q11EdgeS000G036082P08AtanP3 q11EdgeS000G036082P08AtanP4 q11EdgeS000G036082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6ffbe319170a83d0 : q11EdgeS000G036082P08AtanP5 = N3.frac (699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanP5_exact : (q11EdgeS000G036082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P08AtanP5 = N3.frac (699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ffbe319170a83d0
  have hBridge2 : q11EdgeS000G036082P08AtanP4 = N3.frac (751706419457590763743579572586633180136949717944042634382987531847685785454828256321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_403119a7ed8f3e43
  have hBridge3 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge10 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (751706419457590763743579572586633180136949717944042634382987531847685785454828256321 : Int) * (931133742147224634769 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P08AtanP4 * (q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P08AtanP4 * (q11EdgeS000G036082P08AtanDown ^ 2)) = q11EdgeS000G036082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08AtanDown ^ 2) 4 q11EdgeS000G036082P08AtanP4 q11EdgeS000G036082P08AtanP5 q11EdgeS000G036082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da8c891c5575ce31 : q11EdgeS000G036082P08AtanP6 = N3.frac (651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanP6_exact : (q11EdgeS000G036082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P08AtanP6 = N3.frac (651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_da8c891c5575ce31
  have hBridge2 : q11EdgeS000G036082P08AtanP5 = N3.frac (699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ffbe319170a83d0
  have hBridge3 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30514484137 : Int) * (30514484137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (931133742147224634769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P08AtanDown ^ 2) = (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanDown) := pow_two q11EdgeS000G036082P08AtanDown
  have hBridge10 : (q11EdgeS000G036082P08AtanDown ^ 2) = N3.frac (931133742147224634769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (699939211345637801207353691174168641945034257892120372386598284095079780494119701776967865766480340624849 : Int) * (931133742147224634769 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P08AtanP5 * (q11EdgeS000G036082P08AtanDown ^ 2)) = N3.frac (651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P08AtanP5 * (q11EdgeS000G036082P08AtanDown ^ 2)) = q11EdgeS000G036082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P08AtanDown ^ 2) 5 q11EdgeS000G036082P08AtanP5 q11EdgeS000G036082P08AtanP6 q11EdgeS000G036082P08AtanP5_exact hBridge19
def q11EdgeS000G036082P08AtanSeries : QI := ⟨((1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Rat) / (45045 * 2 ^ 507)), ((1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G036082P08AtanShifted : QI := ⟨((1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Rat) / (45045 * 2 ^ 507)), ((1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G036082P08AtanPositive : QI := ⟨((545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971 : Rat) / (859165191650390625 * 2 ^ 507)), ((545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G036082P08AtanValue : QI := ⟨((833071208135 : Rat) / 549755813888), ((104133901017 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_8fa3a2b2df7baac5 : q11EdgeS000G036082P08AtanSeries.lo = N3.frac (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d474edcbc93b7183 : q11EdgeS000G036082P08AtanSeries.hi = N3.frac (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanSeries_exact : atser q11EdgeS000G036082P08AtanRatio = q11EdgeS000G036082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P08AtanRatio q11EdgeS000G036082P08AtanDown q11EdgeS000G036082P08AtanUp q11EdgeS000G036082P08AtanH0 q11EdgeS000G036082P08AtanP6 q11EdgeS000G036082P08AtanSeries
    q11EdgeS000G036082P08AtanDown_exact q11EdgeS000G036082P08AtanUp_exact q11EdgeS000G036082P08AtanH0_exact q11EdgeS000G036082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P08AtanDown = N3.frac (30514484137) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082P08AtanUp = N3.frac (61028968275) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P08AtanH0 = N3.frac (8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d27a0c0bc54cfe3b
  have hBridge7 : q11EdgeS000G036082P08AtanP6 = N3.frac (651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_da8c891c5575ce31
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30514484137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30514484137 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30514484137 : Int) * (8728832134513445179969766518285333164261901228365088468426424325531108946051965600032391559195370854087957356724847114197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (266355809703146373157406550561811519280629800346407306514399750433049948034321493079858098919239840410899116364512797539914583992989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanH0) = N3.frac (266355809703146373157406550561811519280629800346407306514399750433049948034321493079858098919239840410899116364512797539914583992989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30514484137 : Int) * (651737017135840875965718786684628895733458903946853477046127108547831925046248509264675601711177832069169753946070107270774881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19887418870887313583812110472090995260590458704627667116387339271068494382565923127316841182866666012260730343547549441803948469972562697 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanP6) = N3.frac (19887418870887313583812110472090995260590458704627667116387339271068494382565923127316841182866666012260730343547549441803948469972562697) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19887418870887313583812110472090995260590458704627667116387339271068494382565923127316841182866666012260730343547549441803948469972562697 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (19887418870887313583812110472090995260590458704627667116387339271068494382565923127316841182866666012260730343547549441803948469972562697 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanP6) / (13 : Rat)) = N3.frac (19887418870887313583812110472090995260590458704627667116387339271068494382565923127316841182866666012260730343547549441803948469972562697) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((266355809703146373157406550561811519280629800346407306514399750433049948034321493079858098919239840410899116364512797539914583992989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (19887418870887313583812110472090995260590458704627667116387339271068494382565923127316841182866666012260730343547549441803948469972562697 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanH0) - ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanP6) / (13 : Rat))) = N3.frac (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((266355809703146373157406550561811519280629800346407306514399750433049948034321493079858098919239840410899116364512797539914583992989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (19887418870887313583812110472090995260590458704627667116387339271068494382565923127316841182866666012260730343547549441803948469972562697 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1046514350552106958422178102924951369821964799947154356771529477008084033190503383002045585566945983400514891875985314063665320936699143213963507867416495313 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanH0) + ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanP6) / (13 : Rat))) = N3.frac (1046514350552106958422178102924951369821964799947154356771529477008084033190503383002045585566945983400514891875985314063665320936699143213963507867416495313) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61028968275 : Int) * 549755813888 - (30514484137 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G036082P08AtanUp - q11EdgeS000G036082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1046514350552106958422178102924951369821964799947154356771529477008084033190503383002045585566945983400514891875985314063665320936699143213963507867416495313 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanH0) + ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P08AtanUp - q11EdgeS000G036082P08AtanDown)) = N3.frac (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P08AtanSeries.lo = N3.frac (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fa3a2b2df7baac5
  have hBridge52 : q11EdgeS000G036082P08AtanSeries.hi = N3.frac (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d474edcbc93b7183
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanH0) - ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanP6) / (13 : Rat))) = q11EdgeS000G036082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanH0) + ((q11EdgeS000G036082P08AtanDown * q11EdgeS000G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P08AtanUp - q11EdgeS000G036082P08AtanDown)) = q11EdgeS000G036082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e877143f0c1566c5 : q11EdgeS000G036082P08AtanShifted.lo = N3.frac (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e6b123f943e3a19 : q11EdgeS000G036082P08AtanShifted.hi = N3.frac (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanShifted_exact : atanS q11EdgeS000G036082P08AtanReduced = q11EdgeS000G036082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P08AtanReduced q11EdgeS000G036082P08AtanRatio q11EdgeS000G036082P08AtanIndex q11EdgeS000G036082P08AtanSeries q11EdgeS000G036082P08AtanShifted
    q11EdgeS000G036082P08AtanIndex_exact q11EdgeS000G036082P08AtanRatio_exact q11EdgeS000G036082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P08AtanSeries.lo = N3.frac (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8fa3a2b2df7baac5
  have hBridge5 : q11EdgeS000G036082P08AtanSeries.hi = N3.frac (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d474edcbc93b7183
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P08AtanSeries.lo) = N3.frac (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P08AtanSeries.hi) = N3.frac (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P08AtanShifted.lo = N3.frac (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e877143f0c1566c5
  have hBridge17 : q11EdgeS000G036082P08AtanShifted.hi = N3.frac (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e6b123f943e3a19
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P08AtanSeries.lo) = q11EdgeS000G036082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P08AtanSeries.hi) = q11EdgeS000G036082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9883d62236dd55e8 : q11EdgeS000G036082P08AtanPositive.lo = N3.frac (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6692f4be37f4094a : q11EdgeS000G036082P08AtanPositive.hi = N3.frac (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P08AtanPositive_exact : atanP q11EdgeS000G036082P08AtanMagnitude = q11EdgeS000G036082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P08AtanMagnitude q11EdgeS000G036082P08AtanReduced q11EdgeS000G036082P08AtanShifted q11EdgeS000G036082P08AtanPositive
    q11EdgeS000G036082P08AtanReduced_exact q11EdgeS000G036082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P08AtanMagnitude = N3.frac (231060409981576813951) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (1 : Int) * 12825128970000000000 < (231060409981576813951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218235281011576813950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P08AtanShifted.lo = N3.frac (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e877143f0c1566c5
  have hBridge24 : q11EdgeS000G036082P08AtanShifted.hi = N3.frac (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e6b123f943e3a19
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1046514350569272383647884141750950399023140724781437267335047985979086318987173899356432346108732993704774534922969494253162850395723246493318188142272677073 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P08AtanShifted.hi) = N3.frac (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1046514350552106820602365327675868234004039228356557200879650653938350916626242234497379514385098711094805494609989849096804040152181511512600610957557005103 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P08AtanShifted.lo) = N3.frac (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P08AtanPositive.lo = N3.frac (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9883d62236dd55e8
  have hBridge46 : q11EdgeS000G036082P08AtanPositive.hi = N3.frac (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6692f4be37f4094a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P08AtanShifted.hi) = q11EdgeS000G036082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P08AtanShifted.lo) = q11EdgeS000G036082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P08AtanValue_exact : atanI q11EdgeS000G036082P08AtanArgument = q11EdgeS000G036082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P08AtanArgument q11EdgeS000G036082P08AtanMagnitude q11EdgeS000G036082P08AtanPositive q11EdgeS000G036082P08AtanValue
    q11EdgeS000G036082P08AtanMagnitude_exact q11EdgeS000G036082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P08AtanArgument = N3.frac (231060409981576813951) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (0 : Int) * 12825128970000000000 ≤ (231060409981576813951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231060409981576813951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P08AtanPositive.lo = N3.frac (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9883d62236dd55e8
  have hBridge10 : q11EdgeS000G036082P08AtanPositive.hi = N3.frac (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6692f4be37f4094a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1666142416270 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6166474906593488959518479011132745604511866770288986379205447049237344638564877647442638499892375528192219031905791821921095947926595439757177245625425742201263275114496 rfl
  have hInt13 : (545502530324176095709181131399474327580385842839268278632379787295567772643456348724033036555235344242061077162824296314085589320997883522563450622374619511235441155569971 : Int) * 1099511627776 < ((1666142416270 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 353818583522805218400696681861912185576148877770750694876348409581354322497784158789854483836094813824497455495745437178592066457125669037994735657849774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P08AtanPositive.lo) = N3.frac (1666142416270) 1099511627776 := root129_rdn_cert (1666142416270 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1666142416272 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6169367176592289194903656992177446293728621320114525770288125602482387448821356014319814558831588166970843239031278038475533127498438919275985185883967210190240871350271 rfl
  have hInt17 : (545502530324503502843044327528929864608914776165165181801912953461066538752236018963512533581934894192046349706743376493720261338723224151298575203334429630659418005243597 : Int) * 1099511627776 ≤ (1666142416272 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 353815691252806418165311503880867484886932123220925155485265731028109279687527680422977307777155601185718831288619950962037629277553825558475927717591232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G036082P08AtanPositive.hi) = N3.frac (1666142416272) 1099511627776 := root129_rup_cert (1666142416272 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P08AtanValue.lo = N3.frac (833071208135) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G036082P08AtanValue.hi = N3.frac (104133901017) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666142416270 : Int) * 549755813888 = (833071208135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P08AtanPositive.lo) = q11EdgeS000G036082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666142416272 : Int) * 68719476736 = (104133901017 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P08AtanPositive.hi) = q11EdgeS000G036082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P08 : EV := ⟨⟨((-244580538063 : Rat) / 274877906944), ((-489161075125 : Rat) / 549755813888)⟩, ⟨((319113583767 : Rat) / 2199023255552), ((319113587233 : Rat) / 2199023255552)⟩, ⟨((833071208135 : Rat) / 549755813888), ((104133901017 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G036082P08AtU_exact : edge q11EdgeS000G036082P08U q11EdgeS000G036082Y = q11EdgeS000G036082P08 := by
  refine q11Edge082_exact q11EdgeS000G036082P08U q11EdgeS000G036082Y q11EdgeS000G036082P08LogArgument q11EdgeS000G036082P08AtanArgument q11EdgeS000G036082P08LogValue q11EdgeS000G036082P08AtanValue q11EdgeS000G036082P08
    q11EdgeS000G036082P08LogArgument_exact q11EdgeS000G036082P08AtanArgument_exact q11EdgeS000G036082P08LogValue_exact q11EdgeS000G036082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P08U = N3.frac (231060409981576813951) (200156827609215245000) := rfl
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
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (231060409981576813951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231060409981576813951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P08LogValue.lo = N3.frac (319113583767) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082P08LogValue.hi = N3.frac (319113587233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319113583767 : Int) * (2199023255552 : Int) = (319113583767 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.lo) = N3.frac (319113583767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319113587233 : Int) * (2199023255552 : Int) = (319113587233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.hi) = N3.frac (319113587233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P08AtanValue.lo = N3.frac (833071208135) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G036082P08AtanValue.hi = N3.frac (104133901017) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319113583767 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879909671785 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879909671785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88029903734035388979161858048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231060409981576813951 : Int) * (-1879909671785 : Int) * (88029903734035388979161858048000 : Int) = (-86874539898194721242278083814507 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.lo) - (1 : Rat))) = N3.frac (-86874539898194721242278083814507) (88029903734035388979161858048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (833071208135 : Int) * (171933405730537869099925504 : Int) = (16694133883632950267109375 : Int) * 40031365521843049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P08AtanValue.lo) = N3.frac (16694133883632950267109375) (171933405730537869099925504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88029903734035388979161858048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88029903734035388979161858048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-86874539898194721242278083814507 : Int) * 171933405730537869099925504 + (16694133883632950267109375 : Int) * 88029903734035388979161858048000) * (88029903734035388979161858048000 : Int) = (-78327143349774650705518083814507 : Int) * 88029903734035388979161858048000 * 171933405730537869099925504 := rfl
  have hBridge57 : ((q11EdgeS000G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P08AtanValue.lo)) = N3.frac (-78327143349774650705518083814507) (88029903734035388979161858048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319113587233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879909668319 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879909668319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (231060409981576813951 : Int) * (-1879909668319 : Int) * (440149518670176944895809290240000 : Int) = (-434372698690118225215245181918369 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.hi) - (1 : Rat))) = N3.frac (-434372698690118225215245181918369) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21491675716317233637490688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (104133901017 : Int) * (21491675716317233637490688 : Int) = (2086766735456623691390625 : Int) * 40031365521843049 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P08AtanValue.hi) = N3.frac (2086766735456623691390625) (21491675716317233637490688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21491675716317233637490688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-434372698690118225215245181918369 : Int) * 21491675716317233637490688 + (2086766735456623691390625 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (-391635715947966572015565181918369 : Int) * 440149518670176944895809290240000 * 21491675716317233637490688 := rfl
  have hBridge77 : ((q11EdgeS000G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P08AtanValue.hi)) = N3.frac (-391635715947966572015565181918369) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88029903734035388979161858048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-978322152252 : Int) * 88029903734035388979161858048000 ≤ (-78327143349774650705518083814507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63053611221614984293676711149568 rfl
  have hInt80 : (-78327143349774650705518083814507 : Int) * 1099511627776 < ((-978322152252 : Int)+1) * 88029903734035388979161858048000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24976292512420404685485146898431 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P08AtanValue.lo))) = N3.frac (-978322152252) 1099511627776 := root129_rdn_cert (-978322152252 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-978322150250 : Int)-1) * 440149518670176944895809290240000 < (-391635715947966572015565181918369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182290283045281606723486305222655 rfl
  have hInt84 : (-391635715947966572015565181918369 : Int) * 1099511627776 ≤ (-978322150250 : Int) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257859235624895338172322985017344 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P08AtanValue.hi))) = N3.frac (-978322150250) 1099511627776 := root129_rup_cert (-978322150250 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P08.g.lo = N3.frac (-244580538063) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-978322152252 : Int) * 274877906944 = (-244580538063 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P08AtanValue.lo))) = q11EdgeS000G036082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P08.g.hi = N3.frac (-489161075125) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-978322150250 : Int) * 549755813888 = (-489161075125 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P08AtanValue.hi))) = q11EdgeS000G036082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P08.l.lo = N3.frac (319113583767) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319113583767 : Int) * 2199023255552 = (319113583767 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.lo) = q11EdgeS000G036082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P08.l.hi = N3.frac (319113587233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319113587233 : Int) * 2199023255552 = (319113587233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P08LogValue.hi) = q11EdgeS000G036082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P08.a.lo = N3.frac (833071208135) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833071208135 : Int) * 549755813888 = (833071208135 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G036082P08AtanValue.lo = q11EdgeS000G036082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P08.a.hi = N3.frac (104133901017) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (104133901017 : Int) * 68719476736 = (104133901017 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G036082P08AtanValue.hi = q11EdgeS000G036082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P08_exact : edge (q11EdgeS000G036082X - pinnedEdge 8) q11EdgeS000G036082Y = q11EdgeS000G036082P08 := by
  rw [q11EdgeS000G036082P08U_exact]
  exact q11EdgeS000G036082P08AtU_exact

end Li2Lean.P0.Q11Data
end
