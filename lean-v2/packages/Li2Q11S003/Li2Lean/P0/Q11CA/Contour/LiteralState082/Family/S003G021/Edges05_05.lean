/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G021.Coordinates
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
def q11EdgeS003G021082P05U : Rat := ((3777901365362654153773 : Rat) / 2549354891374703322500)
def q11EdgeS003G021082P05LogArgument : Rat := ((14919593691054210704061016235538810730135529 : Rat) / 6499210362176125376919053274892539006250000)
def q11EdgeS003G021082P05AtanArgument : Rat := ((3777901365362654153773 : Rat) / 804397267925000000000)
theorem q11EdgeS003G021082P05U_exact : q11EdgeS003G021082X - pinnedEdge 5 = q11EdgeS003G021082P05U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (28 : Int) * 5098709782749406645000) * (2549354891374703322500 : Int) = (3777901365362654153773 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 5) = N3.frac (3777901365362654153773) (2549354891374703322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P05U = N3.frac (3777901365362654153773) (2549354891374703322500) := rfl
  have hInt9 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3777901365362654153773 : Int) * 2549354891374703322500 = (3777901365362654153773 : Int) * 2549354891374703322500 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 5) = q11EdgeS003G021082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P05LogArgument_exact : q11EdgeS003G021082P05U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P05LogArgument := by
  have hBridge1 : q11EdgeS003G021082P05U = N3.frac (3777901365362654153773) (2549354891374703322500) := rfl
  have hInt2 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3777901365362654153773 : Int) * (3777901365362654153773 : Int) * (6499210362176125376919053274892539006250000 : Int) = (14272538726409006470255391235538810730135529 : Int) * 2549354891374703322500 * 2549354891374703322500 := rfl
  have hBridge6 : (q11EdgeS003G021082P05U * q11EdgeS003G021082P05U) = N3.frac (14272538726409006470255391235538810730135529) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05U ^ 2) = (q11EdgeS003G021082P05U * q11EdgeS003G021082P05U) := pow_two q11EdgeS003G021082P05U
  have hBridge8 : (q11EdgeS003G021082P05U ^ 2) = N3.frac (14272538726409006470255391235538810730135529) (6499210362176125376919053274892539006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321758907170000000 : Int) * (321758907170000000 : Int) * (1039873657948180060307048523982806241 : Int) = (103528794343232677408900000000000000 : Int) * 1019741956549881329 * 1019741956549881329 := rfl
  have hBridge14 : (q11EdgeS003G021082Y * q11EdgeS003G021082Y) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G021082Y ^ 2) = (q11EdgeS003G021082Y * q11EdgeS003G021082Y) := pow_two q11EdgeS003G021082Y
  have hBridge16 : (q11EdgeS003G021082Y ^ 2) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := hBridge15.trans hBridge14
  have hInt17 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14272538726409006470255391235538810730135529 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 6499210362176125376919053274892539006250000) * (6499210362176125376919053274892539006250000 : Int) = (14919593691054210704061016235538810730135529 : Int) * 6499210362176125376919053274892539006250000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P05U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (14919593691054210704061016235538810730135529) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P05LogArgument = N3.frac (14919593691054210704061016235538810730135529) (6499210362176125376919053274892539006250000) := rfl
  have hInt23 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14919593691054210704061016235538810730135529 : Int) * 6499210362176125376919053274892539006250000 = (14919593691054210704061016235538810730135529 : Int) * 6499210362176125376919053274892539006250000 := rfl
  have hBridge26 : ((q11EdgeS003G021082P05U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P05AtanArgument_exact : q11EdgeS003G021082P05U / q11EdgeS003G021082Y = q11EdgeS003G021082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P05U = N3.frac (3777901365362654153773) (2549354891374703322500) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3777901365362654153773 : Int) * 1019741956549881329 * (804397267925000000000 : Int) = (3777901365362654153773 : Int) * 2549354891374703322500 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P05U / q11EdgeS003G021082Y) = N3.frac (3777901365362654153773) (804397267925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P05AtanArgument = N3.frac (3777901365362654153773) (804397267925000000000) := rfl
  have hInt10 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777901365362654153773 : Int) * 804397267925000000000 = (3777901365362654153773 : Int) * 804397267925000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P05U / q11EdgeS003G021082Y) = q11EdgeS003G021082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P05LogK : Int := 1
def q11EdgeS003G021082P05LogDown : Rat := ((1262019986341 : Rat) / 1099511627776)
def q11EdgeS003G021082P05LogUp : Rat := ((631009993171 : Rat) / 549755813888)
def q11EdgeS003G021082P05LogY : Rat := ((162508358565 : Rat) / 2361531614117)
theorem q11EdgeS003G021082P05LogK_exact : logRed q11EdgeS003G021082P05LogArgument = q11EdgeS003G021082P05LogK := by
  have hBridge1 : q11EdgeS003G021082P05LogArgument = N3.frac (14919593691054210704061016235538810730135529) (6499210362176125376919053274892539006250000) := rfl
  have hInt2 : (6499210362176125376919053274892539006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (420706525208511640909705241562938873746569 : Int) * 14919593691054210704061016235538810730135529 + (-965774312494264848561663001449306045143099 : Int) * 6499210362176125376919053274892539006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P05LogArgument.num = (14919593691054210704061016235538810730135529 : Int) ∧ q11EdgeS003G021082P05LogArgument.den = (6499210362176125376919053274892539006250000 : Nat) := N3.canonical hInt2 (420706525208511640909705241562938873746569) (-965774312494264848561663001449306045143099) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14919593691054210704061016235538810730135529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14919593691054210704061016235538810730135529 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14919593691054210704061016235538810730135529 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6499210362176125376919053274892539006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6499210362176125376919053274892539006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6499210362176125376919053274892539006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12998420724352250753838106549785078012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14919593691054210704061016235538810730135529 : Int) * 1 * (12998420724352250753838106549785078012500000 : Int) = (14919593691054210704061016235538810730135529 : Int) * 6499210362176125376919053274892539006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P05LogArgument / pow2z (1 : Int)) = N3.frac (14919593691054210704061016235538810730135529) (12998420724352250753838106549785078012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12998420724352250753838106549785078012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12998420724352250753838106549785078012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14919593691054210704061016235538810730135529 : Int) * 3 ≤ (4 : Int) * 12998420724352250753838106549785078012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7234901824246370903169377492523879859593413 rfl
  have hBridge42 : (q11EdgeS003G021082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12998420724352250753838106549785078012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12998420724352250753838106549785078012499999 rfl
  have hInt45 : (2 : Int) * 12998420724352250753838106549785078012500000 ≤ (14919593691054210704061016235538810730135529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18761939624458130604506835607046276165406587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14919593691054210704061016235538810730135529 : Int) - (Nat.log2 6499210362176125376919053274892539006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G021082P05LogDown_exact : rdn (q11EdgeS003G021082P05LogArgument / pow2z q11EdgeS003G021082P05LogK) = q11EdgeS003G021082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogArgument = N3.frac (14919593691054210704061016235538810730135529) (6499210362176125376919053274892539006250000) := rfl
  have hInt10 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12998420724352250753838106549785078012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14919593691054210704061016235538810730135529 : Int) * 1 * (12998420724352250753838106549785078012500000 : Int) = (14919593691054210704061016235538810730135529 : Int) * 6499210362176125376919053274892539006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P05LogArgument / pow2z q11EdgeS003G021082P05LogK) = N3.frac (14919593691054210704061016235538810730135529) (12998420724352250753838106549785078012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12998420724352250753838106549785078012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1262019986341 : Int) * 12998420724352250753838106549785078012500000 ≤ (14919593691054210704061016235538810730135529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5956438249636793476974816493621120618353504 rfl
  have hInt18 : (14919593691054210704061016235538810730135529 : Int) * 1099511627776 < ((1262019986341 : Int)+1) * 12998420724352250753838106549785078012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7041982474715457276863290056163957394146495 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P05LogArgument / pow2z q11EdgeS003G021082P05LogK)) = N3.frac (1262019986341) 1099511627776 := root129_rdn_cert (1262019986341 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P05LogDown = N3.frac (1262019986341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1262019986341 : Int) * 1099511627776 = (1262019986341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P05LogArgument / pow2z q11EdgeS003G021082P05LogK)) = q11EdgeS003G021082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P05LogUp_exact : rup (q11EdgeS003G021082P05LogArgument / pow2z q11EdgeS003G021082P05LogK) = q11EdgeS003G021082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogArgument = N3.frac (14919593691054210704061016235538810730135529) (6499210362176125376919053274892539006250000) := rfl
  have hInt10 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12998420724352250753838106549785078012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14919593691054210704061016235538810730135529 : Int) * 1 * (12998420724352250753838106549785078012500000 : Int) = (14919593691054210704061016235538810730135529 : Int) * 6499210362176125376919053274892539006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P05LogArgument / pow2z q11EdgeS003G021082P05LogK) = N3.frac (14919593691054210704061016235538810730135529) (12998420724352250753838106549785078012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12998420724352250753838106549785078012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1262019986342 : Int)-1) * 12998420724352250753838106549785078012500000 < (14919593691054210704061016235538810730135529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5956438249636793476974816493621120618353503 rfl
  have hInt18 : (14919593691054210704061016235538810730135529 : Int) * 1099511627776 ≤ (1262019986342 : Int) * 12998420724352250753838106549785078012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7041982474715457276863290056163957394146496 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P05LogArgument / pow2z q11EdgeS003G021082P05LogK)) = N3.frac (1262019986342) 1099511627776 := root129_rup_cert (1262019986342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P05LogUp = N3.frac (631009993171) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1262019986342 : Int) * 549755813888 = (631009993171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P05LogArgument / pow2z q11EdgeS003G021082P05LogK)) = q11EdgeS003G021082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P05LogY_exact : logCoordinate q11EdgeS003G021082P05LogDown = q11EdgeS003G021082P05LogY := by
  have hBridge1 : q11EdgeS003G021082P05LogDown = N3.frac (1262019986341) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1262019986341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (162508358565 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P05LogDown - (1 : Rat)) = N3.frac (162508358565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1262019986341 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2361531614117 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P05LogDown + (1 : Rat)) = N3.frac (2361531614117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162508358565 : Int) * 1099511627776 * (2361531614117 : Int) = (162508358565 : Int) * 1099511627776 * (2361531614117 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P05LogDown - (1 : Rat)) / (q11EdgeS003G021082P05LogDown + (1 : Rat))) = N3.frac (162508358565) (2361531614117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P05LogDown = ((q11EdgeS003G021082P05LogDown - (1 : Rat)) / (q11EdgeS003G021082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P05LogDown = N3.frac (162508358565) (2361531614117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt23 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162508358565 : Int) * 2361531614117 = (162508358565 : Int) * 2361531614117 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P05LogDown = q11EdgeS003G021082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P05LogH0 : Rat := ((59431578574012329897335272571575823231024062135274272913349811567154468271689395959443573604747376385730797427778969770801764 : Rat) / 59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939)
def q11EdgeS003G021082P05LogH1 : Rat := ((10670362638438641709261877647652199468997954904542555623091452079892809159417625548173909244248647691 : Rat) / 31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753)
def q11EdgeS003G021082P05LogH2 : Rat := ((1914375807555735151691516271986507615164177737966268225966897373153457159584 : Rat) / 9539492544617627939379834420265430500123612116258156619204817280206776437295)
def q11EdgeS003G021082P05LogH3 : Rat := ((343376483496889134102860915715007031377919991442631 : Rat) / 2394780872985578494146990969338478269715542318587517)
def q11EdgeS003G021082P05LogH4 : Rat := ((61582827908645892810319604 : Rat) / 552106324882930295975279211)
def q11EdgeS003G021082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P05LogP1 : Rat := ((26408966603490608859225 : Rat) / 5576831564474043393689689)
def q11EdgeS003G021082P05LogP2 : Rat := ((697433517064282305566058603978100055867600625 : Rat) / 31101050298514006417493389212188029476825224916721)
def q11EdgeS003G021082P05LogP3 : Rat := ((18418498460305629074050069795725564198377090810659039185269147015625 : Rat) / 173445318993047780715996989459371463638611129386511938530996677821941389769)
def q11EdgeS003G021082P05LogP4 : Rat := ((486413510724654557907742070810001154861285605851528048382832894787057213813799594500390625 : Rat) / 967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841)
def q11EdgeS003G021082P05LogP5 : Rat := ((12845678160214023326105539978896695697278756500885053500463733237501399008844146340659753616699901103348134765625 : Rat) / 5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449)
def q11EdgeS003G021082P05LogP6 : Rat := ((339241085532280828859538282121832340587487616863406414499340744882591118762477639699598666571646191267482448897217804647269843994140625 : Rat) / 30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361)
theorem q11EdgeS003G021082P05LogH6_exact : hsum (q11EdgeS003G021082P05LogY ^ 2) 6 0 = q11EdgeS003G021082P05LogH6 := by
  have hBridge1 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt2 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge6 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge8 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P05LogH5_exact : hsum (q11EdgeS003G021082P05LogY ^ 2) 5 1 = q11EdgeS003G021082P05LogH5 := by
  have hBridge1 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt2 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge6 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge8 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26408966603490608859225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5576831564474043393689689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH6)) = q11EdgeS003G021082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 5 0 q11EdgeS003G021082P05LogH6 q11EdgeS003G021082P05LogH5 q11EdgeS003G021082P05LogH6_exact hBridge32
theorem q11EdgeS003G021082P05LogH4_exact : hsum (q11EdgeS003G021082P05LogY ^ 2) 4 2 = q11EdgeS003G021082P05LogH4 := by
  have hBridge1 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt2 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge6 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge8 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogH4 = N3.frac (61582827908645892810319604) (552106324882930295975279211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61345147209214477330586579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26408966603490608859225 : Int) * (1 : Int) * (61345147209214477330586579 : Int) = (26408966603490608859225 : Int) * 5576831564474043393689689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH5) = N3.frac (26408966603490608859225) (61345147209214477330586579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61345147209214477330586579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (552106324882930295975279211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61345147209214477330586579 + (26408966603490608859225 : Int) * 9) * (552106324882930295975279211 : Int) = (61582827908645892810319604 : Int) * 9 * 61345147209214477330586579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH5)) = N3.frac (61582827908645892810319604) (552106324882930295975279211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552106324882930295975279211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (552106324882930295975279211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61582827908645892810319604 : Int) * 552106324882930295975279211 = (61582827908645892810319604 : Int) * 552106324882930295975279211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH5)) = q11EdgeS003G021082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 4 1 q11EdgeS003G021082P05LogH5 q11EdgeS003G021082P05LogH4 q11EdgeS003G021082P05LogH5_exact hBridge32
theorem q11EdgeS003G021082P05LogH3_exact : hsum (q11EdgeS003G021082P05LogY ^ 2) 3 3 = q11EdgeS003G021082P05LogH3 := by
  have hBridge1 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt2 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge6 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge8 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogH3 = N3.frac (343376483496889134102860915715007031377919991442631) (2394780872985578494146990969338478269715542318587517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P05LogH4 = N3.frac (61582827908645892810319604) (552106324882930295975279211) := rfl
  have hInt19 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (552106324882930295975279211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342111553283654070592427281334068324245077474083931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26408966603490608859225 : Int) * (61582827908645892810319604 : Int) * (342111553283654070592427281334068324245077474083931 : Int) = (180704316176437644347662054419815304691788194100 : Int) * 5576831564474043393689689 * 552106324882930295975279211 := rfl
  have hBridge23 : ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH4) = N3.frac (180704316176437644347662054419815304691788194100) (342111553283654070592427281334068324245077474083931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342111553283654070592427281334068324245077474083931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2394780872985578494146990969338478269715542318587517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342111553283654070592427281334068324245077474083931 + (180704316176437644347662054419815304691788194100 : Int) * 7) * (2394780872985578494146990969338478269715542318587517 : Int) = (343376483496889134102860915715007031377919991442631 : Int) * 7 * 342111553283654070592427281334068324245077474083931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH4)) = N3.frac (343376483496889134102860915715007031377919991442631) (2394780872985578494146990969338478269715542318587517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2394780872985578494146990969338478269715542318587517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2394780872985578494146990969338478269715542318587517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343376483496889134102860915715007031377919991442631 : Int) * 2394780872985578494146990969338478269715542318587517 = (343376483496889134102860915715007031377919991442631 : Int) * 2394780872985578494146990969338478269715542318587517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH4)) = q11EdgeS003G021082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 3 2 q11EdgeS003G021082P05LogH4 q11EdgeS003G021082P05LogH3 q11EdgeS003G021082P05LogH4_exact hBridge32
theorem q11EdgeS003G021082P05LogH2_exact : hsum (q11EdgeS003G021082P05LogY ^ 2) 2 4 = q11EdgeS003G021082P05LogH2 := by
  have hBridge1 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt2 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge6 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge8 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogH2 = N3.frac (1914375807555735151691516271986507615164177737966268225966897373153457159584) (9539492544617627939379834420265430500123612116258156619204817280206776437295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P05LogH3 = N3.frac (343376483496889134102860915715007031377919991442631) (2394780872985578494146990969338478269715542318587517) := rfl
  have hInt19 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2394780872985578494146990969338478269715542318587517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1907898508923525587875966884053086100024722423251631323840963456041355287459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26408966603490608859225 : Int) * (343376483496889134102860915715007031377919991442631 : Int) * (1907898508923525587875966884053086100024722423251631323840963456041355287459 : Int) = (1295459726441912763109877586684303027891062942927380425186783422420374425 : Int) * 5576831564474043393689689 * 2394780872985578494146990969338478269715542318587517 := rfl
  have hBridge23 : ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH3) = N3.frac (1295459726441912763109877586684303027891062942927380425186783422420374425) (1907898508923525587875966884053086100024722423251631323840963456041355287459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1907898508923525587875966884053086100024722423251631323840963456041355287459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9539492544617627939379834420265430500123612116258156619204817280206776437295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1907898508923525587875966884053086100024722423251631323840963456041355287459 + (1295459726441912763109877586684303027891062942927380425186783422420374425 : Int) * 5) * (9539492544617627939379834420265430500123612116258156619204817280206776437295 : Int) = (1914375807555735151691516271986507615164177737966268225966897373153457159584 : Int) * 5 * 1907898508923525587875966884053086100024722423251631323840963456041355287459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH3)) = N3.frac (1914375807555735151691516271986507615164177737966268225966897373153457159584) (9539492544617627939379834420265430500123612116258156619204817280206776437295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9539492544617627939379834420265430500123612116258156619204817280206776437295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9539492544617627939379834420265430500123612116258156619204817280206776437295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1914375807555735151691516271986507615164177737966268225966897373153457159584 : Int) * 9539492544617627939379834420265430500123612116258156619204817280206776437295 = (1914375807555735151691516271986507615164177737966268225966897373153457159584 : Int) * 9539492544617627939379834420265430500123612116258156619204817280206776437295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH3)) = q11EdgeS003G021082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 2 3 q11EdgeS003G021082P05LogH3 q11EdgeS003G021082P05LogH2 q11EdgeS003G021082P05LogH3_exact hBridge32
theorem q11EdgeS003G021082P05LogH1_exact : hsum (q11EdgeS003G021082P05LogY ^ 2) 1 5 = q11EdgeS003G021082P05LogH1 := by
  have hBridge1 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt2 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge6 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge8 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogH1 = N3.frac (10670362638438641709261877647652199468997954904542555623091452079892809159417625548173909244248647691) (31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P05LogH2 = N3.frac (1914375807555735151691516271986507615164177737966268225966897373153457159584) (9539492544617627939379834420265430500123612116258156619204817280206776437295) := rfl
  have hInt19 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9539492544617627939379834420265430500123612116258156619204817280206776437295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10640028626377679844613953297925979258276283441600810781928726906730603121639045209695260995239310251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26408966603490608859225 : Int) * (1914375807555735151691516271986507615164177737966268225966897373153457159584 : Int) * (10640028626377679844613953297925979258276283441600810781928726906730603121639045209695260995239310251 : Int) = (10111337353653954882641449908740070240557154313914947054241724387402012592860112826216083003112480 : Int) * 5576831564474043393689689 * 9539492544617627939379834420265430500123612116258156619204817280206776437295 := rfl
  have hBridge23 : ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH2) = N3.frac (10111337353653954882641449908740070240557154313914947054241724387402012592860112826216083003112480) (10640028626377679844613953297925979258276283441600810781928726906730603121639045209695260995239310251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10640028626377679844613953297925979258276283441600810781928726906730603121639045209695260995239310251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10640028626377679844613953297925979258276283441600810781928726906730603121639045209695260995239310251 + (10111337353653954882641449908740070240557154313914947054241724387402012592860112826216083003112480 : Int) * 3) * (31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753 : Int) = (10670362638438641709261877647652199468997954904542555623091452079892809159417625548173909244248647691 : Int) * 3 * 10640028626377679844613953297925979258276283441600810781928726906730603121639045209695260995239310251 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH2)) = N3.frac (10670362638438641709261877647652199468997954904542555623091452079892809159417625548173909244248647691) (31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10670362638438641709261877647652199468997954904542555623091452079892809159417625548173909244248647691 : Int) * 31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753 = (10670362638438641709261877647652199468997954904542555623091452079892809159417625548173909244248647691 : Int) * 31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH2)) = q11EdgeS003G021082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 1 4 q11EdgeS003G021082P05LogH2 q11EdgeS003G021082P05LogH1 q11EdgeS003G021082P05LogH2_exact hBridge32
theorem q11EdgeS003G021082P05LogH0_exact : hsum (q11EdgeS003G021082P05LogY ^ 2) 0 6 = q11EdgeS003G021082P05LogH0 := by
  have hBridge1 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt2 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge6 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge8 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P05LogH0 = N3.frac (59431578574012329897335272571575823231024062135274272913349811567154468271689395959443573604747376385730797427778969770801764) (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P05LogH1 = N3.frac (10670362638438641709261877647652199468997954904542555623091452079892809159417625548173909244248647691) (31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753) := rfl
  have hInt19 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26408966603490608859225 : Int) * (10670362638438641709261877647652199468997954904542555623091452079892809159417625548173909244248647691 : Int) * (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 : Int) = (93931083521886675802047068574019537015252499010137213950689210192458363761225846897755616434287774531920524869643480099825 : Int) * 5576831564474043393689689 * 31920085879133039533841859893777937774828850324802432345786180720191809364917135629085782985717930753 := rfl
  have hBridge23 : ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH1) = N3.frac (93931083521886675802047068574019537015252499010137213950689210192458363761225846897755616434287774531920524869643480099825) (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 + (93931083521886675802047068574019537015252499010137213950689210192458363761225846897755616434287774531920524869643480099825 : Int) * 1) * (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 : Int) = (59431578574012329897335272571575823231024062135274272913349811567154468271689395959443573604747376385730797427778969770801764 : Int) * 1 * 59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH1)) = N3.frac (59431578574012329897335272571575823231024062135274272913349811567154468271689395959443573604747376385730797427778969770801764) (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59431578574012329897335272571575823231024062135274272913349811567154468271689395959443573604747376385730797427778969770801764 : Int) * 59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 = (59431578574012329897335272571575823231024062135274272913349811567154468271689395959443573604747376385730797427778969770801764 : Int) * 59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P05LogY ^ 2) * q11EdgeS003G021082P05LogH1)) = q11EdgeS003G021082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 0 5 q11EdgeS003G021082P05LogH1 q11EdgeS003G021082P05LogH0 q11EdgeS003G021082P05LogH1_exact hBridge32
theorem q11EdgeS003G021082P05LogP0_exact : (q11EdgeS003G021082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P05LogP0 := by
  have hBridge1 : q11EdgeS003G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P05LogP1_exact : (q11EdgeS003G021082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P05LogP1 := by
  have hBridge1 : q11EdgeS003G021082P05LogP1 = N3.frac (26408966603490608859225) (5576831564474043393689689) := rfl
  have hBridge2 : q11EdgeS003G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt4 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge8 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge10 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26408966603490608859225 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 1 * 5576831564474043393689689 := rfl
  have hBridge15 : (q11EdgeS003G021082P05LogP0 * (q11EdgeS003G021082P05LogY ^ 2)) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26408966603490608859225 : Int) * 5576831564474043393689689 = (26408966603490608859225 : Int) * 5576831564474043393689689 := rfl
  have hBridge19 : (q11EdgeS003G021082P05LogP0 * (q11EdgeS003G021082P05LogY ^ 2)) = q11EdgeS003G021082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 0 q11EdgeS003G021082P05LogP0 q11EdgeS003G021082P05LogP1 q11EdgeS003G021082P05LogP0_exact hBridge19
theorem q11EdgeS003G021082P05LogP2_exact : (q11EdgeS003G021082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P05LogP2 := by
  have hBridge1 : q11EdgeS003G021082P05LogP2 = N3.frac (697433517064282305566058603978100055867600625) (31101050298514006417493389212188029476825224916721) := rfl
  have hBridge2 : q11EdgeS003G021082P05LogP1 = N3.frac (26408966603490608859225) (5576831564474043393689689) := rfl
  have hBridge3 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt4 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge8 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge10 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge9.trans hBridge8
  have hInt11 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31101050298514006417493389212188029476825224916721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26408966603490608859225 : Int) * (26408966603490608859225 : Int) * (31101050298514006417493389212188029476825224916721 : Int) = (697433517064282305566058603978100055867600625 : Int) * 5576831564474043393689689 * 5576831564474043393689689 := rfl
  have hBridge15 : (q11EdgeS003G021082P05LogP1 * (q11EdgeS003G021082P05LogY ^ 2)) = N3.frac (697433517064282305566058603978100055867600625) (31101050298514006417493389212188029476825224916721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31101050298514006417493389212188029476825224916721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31101050298514006417493389212188029476825224916721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (697433517064282305566058603978100055867600625 : Int) * 31101050298514006417493389212188029476825224916721 = (697433517064282305566058603978100055867600625 : Int) * 31101050298514006417493389212188029476825224916721 := rfl
  have hBridge19 : (q11EdgeS003G021082P05LogP1 * (q11EdgeS003G021082P05LogY ^ 2)) = q11EdgeS003G021082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 1 q11EdgeS003G021082P05LogP1 q11EdgeS003G021082P05LogP2 q11EdgeS003G021082P05LogP1_exact hBridge19
theorem q11EdgeS003G021082P05LogP3_exact : (q11EdgeS003G021082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P05LogP3 := by
  have hBridge1 : q11EdgeS003G021082P05LogP3 = N3.frac (18418498460305629074050069795725564198377090810659039185269147015625) (173445318993047780715996989459371463638611129386511938530996677821941389769) := rfl
  have hBridge2 : q11EdgeS003G021082P05LogP2 = N3.frac (697433517064282305566058603978100055867600625) (31101050298514006417493389212188029476825224916721) := rfl
  have hBridge3 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt4 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge8 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge10 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge9.trans hBridge8
  have hInt11 : (31101050298514006417493389212188029476825224916721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173445318993047780715996989459371463638611129386511938530996677821941389769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (697433517064282305566058603978100055867600625 : Int) * (26408966603490608859225 : Int) * (173445318993047780715996989459371463638611129386511938530996677821941389769 : Int) = (18418498460305629074050069795725564198377090810659039185269147015625 : Int) * 31101050298514006417493389212188029476825224916721 * 5576831564474043393689689 := rfl
  have hBridge15 : (q11EdgeS003G021082P05LogP2 * (q11EdgeS003G021082P05LogY ^ 2)) = N3.frac (18418498460305629074050069795725564198377090810659039185269147015625) (173445318993047780715996989459371463638611129386511938530996677821941389769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173445318993047780715996989459371463638611129386511938530996677821941389769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173445318993047780715996989459371463638611129386511938530996677821941389769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18418498460305629074050069795725564198377090810659039185269147015625 : Int) * 173445318993047780715996989459371463638611129386511938530996677821941389769 = (18418498460305629074050069795725564198377090810659039185269147015625 : Int) * 173445318993047780715996989459371463638611129386511938530996677821941389769 := rfl
  have hBridge19 : (q11EdgeS003G021082P05LogP2 * (q11EdgeS003G021082P05LogY ^ 2)) = q11EdgeS003G021082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 2 q11EdgeS003G021082P05LogP2 q11EdgeS003G021082P05LogP3 q11EdgeS003G021082P05LogP2_exact hBridge19
theorem q11EdgeS003G021082P05LogP4_exact : (q11EdgeS003G021082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P05LogP4 := by
  have hBridge1 : q11EdgeS003G021082P05LogP4 = N3.frac (486413510724654557907742070810001154861285605851528048382832894787057213813799594500390625) (967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841) := rfl
  have hBridge2 : q11EdgeS003G021082P05LogP3 = N3.frac (18418498460305629074050069795725564198377090810659039185269147015625) (173445318993047780715996989459371463638611129386511938530996677821941389769) := rfl
  have hBridge3 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt4 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge8 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge10 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge9.trans hBridge8
  have hInt11 : (173445318993047780715996989459371463638611129386511938530996677821941389769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18418498460305629074050069795725564198377090810659039185269147015625 : Int) * (26408966603490608859225 : Int) * (967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841 : Int) = (486413510724654557907742070810001154861285605851528048382832894787057213813799594500390625 : Int) * 173445318993047780715996989459371463638611129386511938530996677821941389769 * 5576831564474043393689689 := rfl
  have hBridge15 : (q11EdgeS003G021082P05LogP3 * (q11EdgeS003G021082P05LogY ^ 2)) = N3.frac (486413510724654557907742070810001154861285605851528048382832894787057213813799594500390625) (967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (486413510724654557907742070810001154861285605851528048382832894787057213813799594500390625 : Int) * 967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841 = (486413510724654557907742070810001154861285605851528048382832894787057213813799594500390625 : Int) * 967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841 := rfl
  have hBridge19 : (q11EdgeS003G021082P05LogP3 * (q11EdgeS003G021082P05LogY ^ 2)) = q11EdgeS003G021082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 3 q11EdgeS003G021082P05LogP3 q11EdgeS003G021082P05LogP4 q11EdgeS003G021082P05LogP3_exact hBridge19
theorem q11EdgeS003G021082P05LogP5_exact : (q11EdgeS003G021082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P05LogP5 := by
  have hBridge1 : q11EdgeS003G021082P05LogP5 = N3.frac (12845678160214023326105539978896695697278756500885053500463733237501399008844146340659753616699901103348134765625) (5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449) := rfl
  have hBridge2 : q11EdgeS003G021082P05LogP4 = N3.frac (486413510724654557907742070810001154861285605851528048382832894787057213813799594500390625) (967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841) := rfl
  have hBridge3 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt4 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge8 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge10 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge9.trans hBridge8
  have hInt11 : (967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (486413510724654557907742070810001154861285605851528048382832894787057213813799594500390625 : Int) * (26408966603490608859225 : Int) * (5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449 : Int) = (12845678160214023326105539978896695697278756500885053500463733237501399008844146340659753616699901103348134765625 : Int) * 967275329670698167692177572538725387116025767418255525629884264248236647421731382699569181385391841 * 5576831564474043393689689 := rfl
  have hBridge15 : (q11EdgeS003G021082P05LogP4 * (q11EdgeS003G021082P05LogY ^ 2)) = N3.frac (12845678160214023326105539978896695697278756500885053500463733237501399008844146340659753616699901103348134765625) (5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12845678160214023326105539978896695697278756500885053500463733237501399008844146340659753616699901103348134765625 : Int) * 5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449 = (12845678160214023326105539978896695697278756500885053500463733237501399008844146340659753616699901103348134765625 : Int) * 5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449 := rfl
  have hBridge19 : (q11EdgeS003G021082P05LogP4 * (q11EdgeS003G021082P05LogY ^ 2)) = q11EdgeS003G021082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 4 q11EdgeS003G021082P05LogP4 q11EdgeS003G021082P05LogP5 q11EdgeS003G021082P05LogP4_exact hBridge19
theorem q11EdgeS003G021082P05LogP6_exact : (q11EdgeS003G021082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P05LogP6 := by
  have hBridge1 : q11EdgeS003G021082P05LogP6 = N3.frac (339241085532280828859538282121832340587487616863406414499340744882591118762477639699598666571646191267482448897217804647269843994140625) (30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361) := rfl
  have hBridge2 : q11EdgeS003G021082P05LogP5 = N3.frac (12845678160214023326105539978896695697278756500885053500463733237501399008844146340659753616699901103348134765625) (5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449) := rfl
  have hBridge3 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hInt4 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge8 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge10 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge9.trans hBridge8
  have hInt11 : (5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12845678160214023326105539978896695697278756500885053500463733237501399008844146340659753616699901103348134765625 : Int) * (26408966603490608859225 : Int) * (30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361 : Int) = (339241085532280828859538282121832340587487616863406414499340744882591118762477639699598666571646191267482448897217804647269843994140625 : Int) * 5394331590044585747412111409363800335818982694205830518127192941542000900720742737504165271664826237381716082082666026427449 * 5576831564474043393689689 := rfl
  have hBridge15 : (q11EdgeS003G021082P05LogP5 * (q11EdgeS003G021082P05LogY ^ 2)) = N3.frac (339241085532280828859538282121832340587487616863406414499340744882591118762477639699598666571646191267482448897217804647269843994140625) (30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (339241085532280828859538282121832340587487616863406414499340744882591118762477639699598666571646191267482448897217804647269843994140625 : Int) * 30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361 = (339241085532280828859538282121832340587487616863406414499340744882591118762477639699598666571646191267482448897217804647269843994140625 : Int) * 30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361 := rfl
  have hBridge19 : (q11EdgeS003G021082P05LogP5 * (q11EdgeS003G021082P05LogY ^ 2)) = q11EdgeS003G021082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05LogY ^ 2) 5 q11EdgeS003G021082P05LogP5 q11EdgeS003G021082P05LogP6 q11EdgeS003G021082P05LogP5_exact hBridge19
def q11EdgeS003G021082P05LogPositive : QI := ⟨((228422076979 : Rat) / 274877906944), ((913688307917 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082P05LogPositive_exact : logPos q11EdgeS003G021082P05LogArgument q11EdgeS003G021082P05LogK = q11EdgeS003G021082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P05LogArgument q11EdgeS003G021082P05LogK q11EdgeS003G021082P05LogDown q11EdgeS003G021082P05LogUp q11EdgeS003G021082P05LogY q11EdgeS003G021082P05LogH0 q11EdgeS003G021082P05LogP6 q11EdgeS003G021082P05LogPositive
    q11EdgeS003G021082P05LogDown_exact q11EdgeS003G021082P05LogUp_exact q11EdgeS003G021082P05LogY_exact q11EdgeS003G021082P05LogH0_exact q11EdgeS003G021082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P05LogDown = N3.frac (1262019986341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P05LogUp = N3.frac (631009993171) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082P05LogY = N3.frac (162508358565) (2361531614117) := rfl
  have hBridge7 : q11EdgeS003G021082P05LogH0 = N3.frac (59431578574012329897335272571575823231024062135274272913349811567154468271689395959443573604747376385730797427778969770801764) (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939) := rfl
  have hBridge8 : q11EdgeS003G021082P05LogP6 = N3.frac (339241085532280828859538282121832340587487616863406414499340744882591118762477639699598666571646191267482448897217804647269843994140625) (30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1262019986341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1262019986340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2361531614117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2361531614116 rfl
  have hInt15 : (0 : Int) * 2361531614117 ≤ (162508358565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162508358565 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G021082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162508358565 : Int) * (59431578574012329897335272571575823231024062135274272913349811567154468271689395959443573604747376385730797427778969770801764 : Int) * (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 : Int) = (9658128280989567097687230113083653508712315121621991077222318353430322906637616196885518457245256227935354177956884511079748931646508660 : Int) * 2361531614117 * 59337647490490443221533225503001803694008809636264135699399122356962009907928170112545817988313088611198876902909326290701939 := rfl
  have hBridge21 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0) = N3.frac (9658128280989567097687230113083653508712315121621991077222318353430322906637616196885518457245256227935354177956884511079748931646508660) (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9658128280989567097687230113083653508712315121621991077222318353430322906637616196885518457245256227935354177956884511079748931646508660 : Int) * (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 : Int) = (19316256561979134195374460226167307017424630243243982154444636706860645813275232393771036914490512455870708355913769022159497863293017320 : Int) * 1 * 140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) = N3.frac (19316256561979134195374460226167307017424630243243982154444636706860645813275232393771036914490512455870708355913769022159497863293017320) (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71042613660529091121422663291759106546100857487532320267208650574526790422850716071919816436653621536378925595804238907584976680471666244916210297738525745837237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162508358565 : Int) * (339241085532280828859538282121832340587487616863406414499340744882591118762477639699598666571646191267482448897217804647269843994140625 : Int) * (71042613660529091121422663291759106546100857487532320267208650574526790422850716071919816436653621536378925595804238907584976680471666244916210297738525745837237 : Int) = (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125 : Int) * 2361531614117 * 30083278680600101217104625832613505433124842067795715626306475457689525046646714779682873560476808984104982193418121223997747631789243441395177873361 := rfl
  have hBridge31 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) = N3.frac (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125) (71042613660529091121422663291759106546100857487532320267208650574526790422850716071919816436653621536378925595804238907584976680471666244916210297738525745837237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2361531614117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (162508358565 : Int) * (162508358565 : Int) * (5576831564474043393689689 : Int) = (26408966603490608859225 : Int) * 2361531614117 * 2361531614117 := rfl
  have hBridge36 : (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) = N3.frac (26408966603490608859225) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G021082P05LogY ^ 2) = (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogY) := pow_two q11EdgeS003G021082P05LogY
  have hBridge38 : (q11EdgeS003G021082P05LogY ^ 2) = N3.frac (26408966603490608859225) (5576831564474043393689689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5576831564474043393689689 - (26408966603490608859225 : Int) * 1) * (5576831564474043393689689 : Int) = (5550422597870552784830464 : Int) * 1 * 5576831564474043393689689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2)) = N3.frac (5550422597870552784830464) (5576831564474043393689689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71042613660529091121422663291759106546100857487532320267208650574526790422850716071919816436653621536378925595804238907584976680471666244916210297738525745837237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5576831564474043393689689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70706192882907391296448635306866382135808498290771326066063704071505057938023261238334486037214863798754296185023644045207756689033449560581036178749988444045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5550422597870552784830464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125 : Int) * 5576831564474043393689689 * (70706192882907391296448635306866382135808498290771326066063704071505057938023261238334486037214863798754296185023644045207756689033449560581036178749988444045312 : Int) = (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125 : Int) * 71042613660529091121422663291759106546100857487532320267208650574526790422850716071919816436653621536378925595804238907584976680471666244916210297738525745837237 * (5550422597870552784830464 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))) = N3.frac (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125) (70706192882907391296448635306866382135808498290771326066063704071505057938023261238334486037214863798754296185023644045207756689033449560581036178749988444045312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70706192882907391296448635306866382135808498290771326066063704071505057938023261238334486037214863798754296185023644045207756689033449560581036178749988444045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125 : Int) * (35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656 : Int) = (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125 : Int) * 1 * 70706192882907391296448635306866382135808498290771326066063704071505057938023261238334486037214863798754296185023644045207756689033449560581036178749988444045312 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2)))) = N3.frac (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125) (35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G021082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G021082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G021082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((631009993171 : Int) * 1099511627776 - (1262019986341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G021082P05LogUp - q11EdgeS003G021082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1262019986341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1262019986341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1262019986341 : Int) = (1 : Int) * 1099511627776 * (1262019986341 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G021082P05LogUp - q11EdgeS003G021082P05LogDown) / q11EdgeS003G021082P05LogDown) = N3.frac (1) (1262019986341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((19316256561979134195374460226167307017424630243243982154444636706860645813275232393771036914490512455870708355913769022159497863293017320 : Int) * 35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656 - (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125 : Int) * 140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863) * (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) = (53606693463936562786884593957593509378763622091319070927775383680976647574787584737492195699445988988307018434086795763032905987469016772532699229033083742583865 : Int) * 140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 * 35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) = N3.frac (53606693463936562786884593957593509378763622091319070927775383680976647574787584737492195699445988988307018434086795763032905987469016772532699229033083742583865) (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G021082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((53606693463936562786884593957593509378763622091319070927775383680976647574787584737492195699445988988307018434086795763032905987469016772532699229033083742583865 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216) * (185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 : Int) = (154094974427685105896390091524488216134501270266191461853588472180567230421280678928886469479716850485577659099293067460826217932526213247233957469014292462815106737773216440461 : Int) * 388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) + ((q11EdgeS003G021082P05LogK : Rat) * L2.lo)) = N3.frac (154094974427685105896390091524488216134501270266191461853588472180567230421280678928886469479716850485577659099293067460826217932526213247233957469014292462815106737773216440461) (185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((19316256561979134195374460226167307017424630243243982154444636706860645813275232393771036914490512455870708355913769022159497863293017320 : Int) * 35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656 + (55129511967659726818581247171398859019004640393735790234779880725494306354137215340097258993820958512812609630233359828520651156111416446533203125 : Int) * 140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863) * (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) = (53606693463937775636147882471583518166201392866217489029864045868361812732163545612231986718183471128004882495174077640444771121385244226858133680194907473052615 : Int) * 140127730456123450788910099433649198706274997382744628035959932126649676710318158121174483106059101989962133615025051208574374375611672863 * 35353096441453695648224317653433191067904249145385663033031852035752528969011630619167243018607431899377148092511822022603878344516724780290518089374994222022656 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) = N3.frac (53606693463937775636147882471583518166201392866217489029864045868361812732163545612231986718183471128004882495174077640444771121385244226858133680194907473052615) (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1262019986341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((53606693463937775636147882471583518166201392866217489029864045868361812732163545612231986718183471128004882495174077640444771121385244226858133680194907473052615 : Int) * 1262019986341 + (1 : Int) * 388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216) * (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) = (53606693464245919774168620204230959715795828158572078021219629239694488633834119739090118867884796547550599406528965773132087524155958959774312908325434545537991 : Int) * 388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 * 1262019986341 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) + ((q11EdgeS003G021082P05LogUp - q11EdgeS003G021082P05LogDown) / q11EdgeS003G021082P05LogDown)) = N3.frac (53606693464245919774168620204230959715795828158572078021219629239694488633834119739090118867884796547550599406528965773132087524155958959774312908325434545537991) (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G021082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((53606693464245919774168620204230959715795828158572078021219629239694488633834119739090118867884796547550599406528965773132087524155958959774312908325434545537991 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216) * (185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 : Int) = (154094974427832618803262321247223354545623913527834286119636518435353284723691703677684458842003387415687837400935891519832112672490017601658556325502536889321779453429079695219 : Int) * 388884060855990652130467494187765101746946740599242293363350372393277818659127936810839673204681750893148629017630042248642661789683972583195698983124936442249216 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) + ((q11EdgeS003G021082P05LogUp - q11EdgeS003G021082P05LogDown) / q11EdgeS003G021082P05LogDown)) + ((q11EdgeS003G021082P05LogK : Rat) * L2.hi)) = N3.frac (154094974427832618803262321247223354545623913527834286119636518435353284723691703677684458842003387415687837400935891519832112672490017601658556325502536889321779453429079695219) (185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (913688307916 : Int) * 185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 ≤ (154094974427685105896390091524488216134501270266191461853588472180567230421280678928886469479716850485577659099293067460826217932526213247233957469014292462815106737773216440461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13242748454339091629860908168318934743795618022359510440831422689223686458729080441365008959954079309823411893037117569897197087951436016947183930138021244214393986438697844736 rfl
  have hInt114 : (154094974427685105896390091524488216134501270266191461853588472180567230421280678928886469479716850485577659099293067460826217932526213247233957469014292462815106737773216440461 : Int) * 1099511627776 < ((913688307916 : Int)+1) * 185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172191621994722613067970958185557704501689087234694958364171921080459111287513412621054726569316927700230522689496738940571601449152203863803328661760389763785606013561302155263 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) + ((q11EdgeS003G021082P05LogK : Rat) * L2.lo))) = N3.frac (913688307916) 1099511627776 := root129_rdn_cert (913688307916 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((913688307917 : Int)-1) * 185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 < (154094974427832618803262321247223354545623913527834286119636518435353284723691703677684458842003387415687837400935891519832112672490017601658556325502536889321779453429079695219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175434904807393890924982097494438730924455190694759338665186419357497669417827863564967414315334170774720027960183915486815962142938952570165032327049340160679000663872654802943 rfl
  have hInt118 : (154094974427832618803262321247223354545623913527834286119636518435353284723691703677684458842003387415687837400935891519832112672490017601658556325502536889321779453429079695219 : Int) * 1099511627776 ≤ (913688307917 : Int) * 185434370449061704697831866353876639245484705257054468805003343769682797746242493062419735529271007010053934582533856510468798537103639880750512591898411008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9999465641667813772849768859437908321029514562295130139816924412185128328414629497452321213936836235333906622349941023652836394164687310585480264849070847320999336127345197056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) + ((q11EdgeS003G021082P05LogUp - q11EdgeS003G021082P05LogDown) / q11EdgeS003G021082P05LogDown)) + ((q11EdgeS003G021082P05LogK : Rat) * L2.hi))) = N3.frac (913688307917) 1099511627776 := root129_rup_cert (913688307917 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G021082P05LogPositive.lo = N3.frac (228422076979) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G021082P05LogPositive.hi = N3.frac (913688307917) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (913688307916 : Int) * 274877906944 = (228422076979 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) + ((q11EdgeS003G021082P05LogK : Rat) * L2.lo))) = q11EdgeS003G021082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (913688307917 : Int) * 1099511627776 = (913688307917 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G021082P05LogY * q11EdgeS003G021082P05LogP6) / ((1 : Rat) - (q11EdgeS003G021082P05LogY ^ 2))))) + ((q11EdgeS003G021082P05LogUp - q11EdgeS003G021082P05LogDown) / q11EdgeS003G021082P05LogDown)) + ((q11EdgeS003G021082P05LogK : Rat) * L2.hi))) = q11EdgeS003G021082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G021082P05LogValue : QI := ⟨((228422076979 : Rat) / 274877906944), ((913688307917 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G021082P05LogValue_exact : logI q11EdgeS003G021082P05LogArgument = q11EdgeS003G021082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P05LogArgument q11EdgeS003G021082P05LogK q11EdgeS003G021082P05LogPositive q11EdgeS003G021082P05LogValue q11EdgeS003G021082P05LogK_exact q11EdgeS003G021082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P05LogArgument = N3.frac (14919593691054210704061016235538810730135529) (6499210362176125376919053274892539006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6499210362176125376919053274892539006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6499210362176125376919053274892539006249999 rfl
  have hInt7 : (0 : Int) * 6499210362176125376919053274892539006250000 < (14919593691054210704061016235538810730135529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14919593691054210704061016235538810730135528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P05LogPositive.lo = N3.frac (228422076979) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G021082P05LogPositive.hi = N3.frac (913688307917) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G021082P05LogValue.lo = N3.frac (228422076979) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G021082P05LogValue.hi = N3.frac (913688307917) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (228422076979 : Int) * 274877906944 = (228422076979 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G021082P05LogPositive.lo = q11EdgeS003G021082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (913688307917 : Int) * 1099511627776 = (913688307917 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G021082P05LogPositive.hi = q11EdgeS003G021082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P05AtanMagnitude : Rat := ((3777901365362654153773 : Rat) / 804397267925000000000)
def q11EdgeS003G021082P05AtanReduced : Rat := ((804397267925000000000 : Rat) / 3777901365362654153773)
def q11EdgeS003G021082P05AtanRatio : Rat := ((-560312293662654153773 : Rat) / 15916002729375616615092)
def q11EdgeS003G021082P05AtanDown : Rat := ((-4838446975 : Rat) / 137438953472)
def q11EdgeS003G021082P05AtanUp : Rat := ((-38707575799 : Rat) / 1099511627776)
def q11EdgeS003G021082P05AtanIndex : Nat := 1
theorem q11EdgeS003G021082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P05AtanArgument = q11EdgeS003G021082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P05AtanArgument = N3.frac (3777901365362654153773) (804397267925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (804397267925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804397267924999999999 rfl
  have hInt5 : (0 : Int) * 804397267925000000000 ≤ (3777901365362654153773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3777901365362654153773 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P05AtanMagnitude = N3.frac (3777901365362654153773) (804397267925000000000) := rfl
  have hInt8 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3777901365362654153773 : Int) * 804397267925000000000 = (3777901365362654153773 : Int) * 804397267925000000000 := rfl
  have hBridge11 : q11EdgeS003G021082P05AtanArgument = q11EdgeS003G021082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P05AtanMagnitude = q11EdgeS003G021082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P05AtanMagnitude = N3.frac (3777901365362654153773) (804397267925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (804397267925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804397267924999999999 rfl
  have hInt5 : (1 : Int) * 804397267925000000000 < (3777901365362654153773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2973504097437654153772 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (804397267925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 804397267925000000000 * (3777901365362654153773 : Int) = (804397267925000000000 : Int) * 1 * (3777901365362654153773 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P05AtanMagnitude) = N3.frac (804397267925000000000) (3777901365362654153773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P05AtanReduced = N3.frac (804397267925000000000) (3777901365362654153773) := rfl
  have hInt14 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (804397267925000000000 : Int) * 3777901365362654153773 = (804397267925000000000 : Int) * 3777901365362654153773 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P05AtanMagnitude) = q11EdgeS003G021082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P05AtanIndex_exact : atIdx q11EdgeS003G021082P05AtanReduced = q11EdgeS003G021082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P05AtanReduced = N3.frac (804397267925000000000) (3777901365362654153773) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3777901365362654153773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3777901365362654153772 rfl
  have hInt12 : (1 : Int) * 3777901365362654153773 ≤ (804397267925000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2657276778037345846227 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3777901365362654153773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3777901365362654153772 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (804397267925000000000 : Int) * 8 < (3 : Int) * 3777901365362654153773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4898525952687962461318 rfl
  have hBridge25 : q11EdgeS003G021082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P05AtanIndex]
theorem q11EdgeS003G021082P05AtanRatio_exact : (q11EdgeS003G021082P05AtanReduced - (q11EdgeS003G021082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P05AtanReduced * ((q11EdgeS003G021082P05AtanIndex : Rat) / 4)) = q11EdgeS003G021082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P05AtanReduced = N3.frac (804397267925000000000) (3777901365362654153773) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15111605461450616615092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((804397267925000000000 : Int) * 4 - (1 : Int) * 3777901365362654153773) * (15111605461450616615092 : Int) = (-560312293662654153773 : Int) * 3777901365362654153773 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P05AtanReduced - ((q11EdgeS003G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-560312293662654153773) (15111605461450616615092) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (804397267925000000000 : Int) * (1 : Int) * (3777901365362654153773 : Int) = (201099316981250000000 : Int) * 3777901365362654153773 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P05AtanReduced * ((q11EdgeS003G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (201099316981250000000) (3777901365362654153773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3777901365362654153773 + (201099316981250000000 : Int) * 1) * (3777901365362654153773 : Int) = (3979000682343904153773 : Int) * 1 * 3777901365362654153773 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P05AtanReduced * ((q11EdgeS003G021082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3979000682343904153773) (3777901365362654153773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15111605461450616615092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3777901365362654153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15916002729375616615092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3979000682343904153773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-560312293662654153773 : Int) * 3777901365362654153773 * (15916002729375616615092 : Int) = (-560312293662654153773 : Int) * 15111605461450616615092 * (3979000682343904153773 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P05AtanReduced - ((q11EdgeS003G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P05AtanReduced * ((q11EdgeS003G021082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-560312293662654153773) (15916002729375616615092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P05AtanRatio = N3.frac (-560312293662654153773) (15916002729375616615092) := rfl
  have hInt35 : (15916002729375616615092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15916002729375616615092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-560312293662654153773 : Int) * 15916002729375616615092 = (-560312293662654153773 : Int) * 15916002729375616615092 := rfl
  have hBridge38 : ((q11EdgeS003G021082P05AtanReduced - ((q11EdgeS003G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P05AtanReduced * ((q11EdgeS003G021082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P05AtanDown_exact : rdn q11EdgeS003G021082P05AtanRatio = q11EdgeS003G021082P05AtanDown := by
  have hBridge1 : q11EdgeS003G021082P05AtanRatio = N3.frac (-560312293662654153773) (15916002729375616615092) := rfl
  have hInt2 : 0 < (15916002729375616615092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-38707575800 : Int) * 15916002729375616615092 ≤ (-560312293662654153773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12384569164933971974752 rfl
  have hInt4 : (-560312293662654153773 : Int) * 1099511627776 < ((-38707575800 : Int)+1) * 15916002729375616615092 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3531433564441644640339 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P05AtanRatio) = N3.frac (-38707575800) 1099511627776 := root129_rdn_cert (-38707575800 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38707575800 : Int) * 137438953472 = (-4838446975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P05AtanRatio) = q11EdgeS003G021082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P05AtanUp_exact : rup q11EdgeS003G021082P05AtanRatio = q11EdgeS003G021082P05AtanUp := by
  have hBridge1 : q11EdgeS003G021082P05AtanRatio = N3.frac (-560312293662654153773) (15916002729375616615092) := rfl
  have hInt2 : 0 < (15916002729375616615092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-38707575799 : Int)-1) * 15916002729375616615092 < (-560312293662654153773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12384569164933971974751 rfl
  have hInt4 : (-560312293662654153773 : Int) * 1099511627776 ≤ (-38707575799 : Int) * 15916002729375616615092 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3531433564441644640340 rfl
  have hBridge5 : (rup q11EdgeS003G021082P05AtanRatio) = N3.frac (-38707575799) 1099511627776 := root129_rup_cert (-38707575799 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P05AtanUp = N3.frac (-38707575799) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38707575799 : Int) * 1099511627776 = (-38707575799 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P05AtanRatio) = q11EdgeS003G021082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P05AtanH0 : Rat := ((1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457 : Rat) / (693 * 2 ^ 370))
def q11EdgeS003G021082P05AtanH1 : Rat := ((29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991 : Rat) / (693 * 2 ^ 296))
def q11EdgeS003G021082P05AtanH2 : Rat := ((4666679922494002750831847106859510333244318626217205263613698367929797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G021082P05AtanH3 : Rat := ((35290364509524372233975166176070006185061408319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G021082P05AtanH4 : Rat := ((207573430124095409546999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G021082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P05AtanP1 : Rat := ((23410569129886650625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G021082P05AtanP2 : Rat := ((548054746985201810141453260580812890625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G021082P05AtanP3 : Rat := ((12830273541259604400281070876062621738893144128105712890625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G021082P05AtanP4 : Rat := ((300364005693013572602251388302974559219266359659107416495202988916168212890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G021082P05AtanP5 : Rat := ((7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G021082P05AtanP6 : Rat := ((164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G021082P05AtanH6_exact : hsum (-q11EdgeS003G021082P05AtanDown ^ 2) 6 0 = q11EdgeS003G021082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge8 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (-23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P05AtanH5_exact : hsum (-q11EdgeS003G021082P05AtanDown ^ 2) 5 1 = q11EdgeS003G021082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge8 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (-23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23410569129886650625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH6)) = q11EdgeS003G021082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P05AtanDown ^ 2) 5 0 q11EdgeS003G021082P05AtanH6 q11EdgeS003G021082P05AtanH5 q11EdgeS003G021082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_928b621e272bc912 : q11EdgeS003G021082P05AtanH4 = N3.frac (207573430124095409546999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanH4_exact : hsum (-q11EdgeS003G021082P05AtanDown ^ 2) 4 2 = q11EdgeS003G021082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge8 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (-23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P05AtanH4 = N3.frac (207573430124095409546999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_928b621e272bc912
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23410569129886650625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-23410569129886650625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH5) = N3.frac (-23410569129886650625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-23410569129886650625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207573430124095409546999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH5)) = N3.frac (207573430124095409546999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207573430124095409546999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207573430124095409546999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH5)) = q11EdgeS003G021082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P05AtanDown ^ 2) 4 1 q11EdgeS003G021082P05AtanH5 q11EdgeS003G021082P05AtanH4 q11EdgeS003G021082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43cbffcd908a8218 : q11EdgeS003G021082P05AtanH3 = N3.frac (35290364509524372233975166176070006185061408319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanH3_exact : hsum (-q11EdgeS003G021082P05AtanDown ^ 2) 3 3 = q11EdgeS003G021082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge8 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (-23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P05AtanH3 = N3.frac (35290364509524372233975166176070006185061408319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_43cbffcd908a8218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P05AtanH4 = N3.frac (207573430124095409546999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_928b621e272bc912
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23410569129886650625 : Int) * (207573430124095409546999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-4859412135447831745344509686428348630224375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH4) = N3.frac (-4859412135447831745344509686428348630224375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-4859412135447831745344509686428348630224375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35290364509524372233975166176070006185061408319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH4)) = N3.frac (35290364509524372233975166176070006185061408319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35290364509524372233975166176070006185061408319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35290364509524372233975166176070006185061408319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH4)) = q11EdgeS003G021082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P05AtanDown ^ 2) 3 2 q11EdgeS003G021082P05AtanH4 q11EdgeS003G021082P05AtanH3 q11EdgeS003G021082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b471b8bbbe293a4f : q11EdgeS003G021082P05AtanH2 = N3.frac (4666679922494002750831847106859510333244318626217205263613698367929797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanH2_exact : hsum (-q11EdgeS003G021082P05AtanDown ^ 2) 2 4 = q11EdgeS003G021082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge8 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (-23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P05AtanH2 = N3.frac (4666679922494002750831847106859510333244318626217205263613698367929797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b471b8bbbe293a4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P05AtanH3 = N3.frac (35290364509524372233975166176070006185061408319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_43cbffcd908a8218
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23410569129886650625 : Int) * (35290364509524372233975166176070006185061408319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-826167517969118718842651393328136192663328997589783747500421549375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH3) = N3.frac (-826167517969118718842651393328136192663328997589783747500421549375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-826167517969118718842651393328136192663328997589783747500421549375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666679922494002750831847106859510333244318626217205263613698367929797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH3)) = N3.frac (4666679922494002750831847106859510333244318626217205263613698367929797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666679922494002750831847106859510333244318626217205263613698367929797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666679922494002750831847106859510333244318626217205263613698367929797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH3)) = q11EdgeS003G021082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P05AtanDown ^ 2) 2 3 q11EdgeS003G021082P05AtanH3 q11EdgeS003G021082P05AtanH2 q11EdgeS003G021082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b423f74610a91bd3 : q11EdgeS003G021082P05AtanH1 = N3.frac (29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanH1_exact : hsum (-q11EdgeS003G021082P05AtanDown ^ 2) 1 5 = q11EdgeS003G021082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge8 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (-23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P05AtanH1 = N3.frac (29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b423f74610a91bd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P05AtanH2 = N3.frac (4666679922494002750831847106859510333244318626217205263613698367929797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b471b8bbbe293a4f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23410569129886650625 : Int) * (4666679922494002750831847106859510333244318626217205263613698367929797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-21849926586519985631243875609533998650941474933945045796129156085302272940784649493234625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH2) = N3.frac (-21849926586519985631243875609533998650941474933945045796129156085302272940784649493234625) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-21849926586519985631243875609533998650941474933945045796129156085302272940784649493234625 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH2)) = N3.frac (29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH2)) = q11EdgeS003G021082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P05AtanDown ^ 2) 1 4 q11EdgeS003G021082P05AtanH2 q11EdgeS003G021082P05AtanH1 q11EdgeS003G021082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8372589e5237970b : q11EdgeS003G021082P05AtanH0 = N3.frac (1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanH0_exact : hsum (-q11EdgeS003G021082P05AtanDown ^ 2) 0 6 = q11EdgeS003G021082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge8 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (-23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P05AtanH0 = N3.frac (1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8372589e5237970b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P05AtanH1 = N3.frac (29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b423f74610a91bd3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23410569129886650625 : Int) * (29387856981742622884869440750800863201529633458618009572763148581468577742392389046029564991 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-687986457450307725692286161006202062777379797233184024369660015234114856246314755478690794942509030406748269375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH1) = N3.frac (-687986457450307725692286161006202062777379797233184024369660015234114856246314755478690794942509030406748269375) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-687986457450307725692286161006202062777379797233184024369660015234114856246314755478690794942509030406748269375 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH1)) = N3.frac (1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P05AtanDown ^ 2)) * q11EdgeS003G021082P05AtanH1)) = q11EdgeS003G021082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P05AtanDown ^ 2) 0 5 q11EdgeS003G021082P05AtanH1 q11EdgeS003G021082P05AtanH0 q11EdgeS003G021082P05AtanH1_exact hBridge33
theorem q11EdgeS003G021082P05AtanP0_exact : (q11EdgeS003G021082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8f0dbabdea962274 : q11EdgeS003G021082P05AtanP1 = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanP1_exact : (q11EdgeS003G021082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P05AtanP1 = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8f0dbabdea962274
  have hBridge2 : q11EdgeS003G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge10 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23410569129886650625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P05AtanP0 * (q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23410569129886650625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (23410569129886650625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P05AtanP0 * (q11EdgeS003G021082P05AtanDown ^ 2)) = q11EdgeS003G021082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05AtanDown ^ 2) 0 q11EdgeS003G021082P05AtanP0 q11EdgeS003G021082P05AtanP1 q11EdgeS003G021082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_35ec69be3b45f6e0 : q11EdgeS003G021082P05AtanP2 = N3.frac (548054746985201810141453260580812890625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanP2_exact : (q11EdgeS003G021082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P05AtanP2 = N3.frac (548054746985201810141453260580812890625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_35ec69be3b45f6e0
  have hBridge2 : q11EdgeS003G021082P05AtanP1 = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8f0dbabdea962274
  have hBridge3 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge10 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23410569129886650625 : Int) * (23410569129886650625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (548054746985201810141453260580812890625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P05AtanP1 * (q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (548054746985201810141453260580812890625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (548054746985201810141453260580812890625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (548054746985201810141453260580812890625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P05AtanP1 * (q11EdgeS003G021082P05AtanDown ^ 2)) = q11EdgeS003G021082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05AtanDown ^ 2) 1 q11EdgeS003G021082P05AtanP1 q11EdgeS003G021082P05AtanP2 q11EdgeS003G021082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2800d3d8c6cb9cae : q11EdgeS003G021082P05AtanP3 = N3.frac (12830273541259604400281070876062621738893144128105712890625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanP3_exact : (q11EdgeS003G021082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P05AtanP3 = N3.frac (12830273541259604400281070876062621738893144128105712890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2800d3d8c6cb9cae
  have hBridge2 : q11EdgeS003G021082P05AtanP2 = N3.frac (548054746985201810141453260580812890625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_35ec69be3b45f6e0
  have hBridge3 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge10 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (548054746985201810141453260580812890625 : Int) * (23410569129886650625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (12830273541259604400281070876062621738893144128105712890625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P05AtanP2 * (q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (12830273541259604400281070876062621738893144128105712890625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12830273541259604400281070876062621738893144128105712890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (12830273541259604400281070876062621738893144128105712890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P05AtanP2 * (q11EdgeS003G021082P05AtanDown ^ 2)) = q11EdgeS003G021082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05AtanDown ^ 2) 2 q11EdgeS003G021082P05AtanP2 q11EdgeS003G021082P05AtanP3 q11EdgeS003G021082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_60d6182d147c9864 : q11EdgeS003G021082P05AtanP4 = N3.frac (300364005693013572602251388302974559219266359659107416495202988916168212890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanP4_exact : (q11EdgeS003G021082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P05AtanP4 = N3.frac (300364005693013572602251388302974559219266359659107416495202988916168212890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_60d6182d147c9864
  have hBridge2 : q11EdgeS003G021082P05AtanP3 = N3.frac (12830273541259604400281070876062621738893144128105712890625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2800d3d8c6cb9cae
  have hBridge3 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge10 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12830273541259604400281070876062621738893144128105712890625 : Int) * (23410569129886650625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (300364005693013572602251388302974559219266359659107416495202988916168212890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P05AtanP3 * (q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (300364005693013572602251388302974559219266359659107416495202988916168212890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300364005693013572602251388302974559219266359659107416495202988916168212890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (300364005693013572602251388302974559219266359659107416495202988916168212890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P05AtanP3 * (q11EdgeS003G021082P05AtanDown ^ 2)) = q11EdgeS003G021082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05AtanDown ^ 2) 3 q11EdgeS003G021082P05AtanP3 q11EdgeS003G021082P05AtanP4 q11EdgeS003G021082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c12b3bf41bfb7de : q11EdgeS003G021082P05AtanP5 = N3.frac (7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanP5_exact : (q11EdgeS003G021082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P05AtanP5 = N3.frac (7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9c12b3bf41bfb7de
  have hBridge2 : q11EdgeS003G021082P05AtanP4 = N3.frac (300364005693013572602251388302974559219266359659107416495202988916168212890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_60d6182d147c9864
  have hBridge3 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge10 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (300364005693013572602251388302974559219266359659107416495202988916168212890625 : Int) * (23410569129886650625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P05AtanP4 * (q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P05AtanP4 * (q11EdgeS003G021082P05AtanDown ^ 2)) = q11EdgeS003G021082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05AtanDown ^ 2) 4 q11EdgeS003G021082P05AtanP4 q11EdgeS003G021082P05AtanP5 q11EdgeS003G021082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_78c03803d76faeaa : q11EdgeS003G021082P05AtanP6 = N3.frac (164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanP6_exact : (q11EdgeS003G021082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P05AtanP6 = N3.frac (164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_78c03803d76faeaa
  have hBridge2 : q11EdgeS003G021082P05AtanP5 = N3.frac (7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9c12b3bf41bfb7de
  have hBridge3 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4838446975 : Int) * (-4838446975 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23410569129886650625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P05AtanDown ^ 2) = (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanDown) := pow_two q11EdgeS003G021082P05AtanDown
  have hBridge10 : (q11EdgeS003G021082P05AtanDown ^ 2) = N3.frac (23410569129886650625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7031692319405961727115480589184276984776889463754573078130766846686983773292754097080230712890625 : Int) * (23410569129886650625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P05AtanP5 * (q11EdgeS003G021082P05AtanDown ^ 2)) = N3.frac (164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P05AtanP5 * (q11EdgeS003G021082P05AtanDown ^ 2)) = q11EdgeS003G021082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P05AtanDown ^ 2) 5 q11EdgeS003G021082P05AtanP5 q11EdgeS003G021082P05AtanP6 q11EdgeS003G021082P05AtanP5_exact hBridge19
def q11EdgeS003G021082P05AtanSeries : QI := ⟨((-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275 : Rat) / (9009 * 2 ^ 481)), ((-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS003G021082P05AtanShifted : QI := ⟨((5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G021082P05AtanPositive : QI := ⟨((36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529 : Rat) / (4295825958251953125 * 2 ^ 481)), ((36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G021082P05AtanValue : QI := ⟨((748221767255 : Rat) / 549755813888), ((93527720907 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_755369b2da3b872a : q11EdgeS003G021082P05AtanSeries.lo = N3.frac (-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5cb50de9631ac42 : q11EdgeS003G021082P05AtanSeries.hi = N3.frac (-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanSeries_exact : atser q11EdgeS003G021082P05AtanRatio = q11EdgeS003G021082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P05AtanRatio q11EdgeS003G021082P05AtanDown q11EdgeS003G021082P05AtanUp q11EdgeS003G021082P05AtanH0 q11EdgeS003G021082P05AtanP6 q11EdgeS003G021082P05AtanSeries
    q11EdgeS003G021082P05AtanDown_exact q11EdgeS003G021082P05AtanUp_exact q11EdgeS003G021082P05AtanH0_exact q11EdgeS003G021082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P05AtanDown = N3.frac (-4838446975) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G021082P05AtanUp = N3.frac (-38707575799) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082P05AtanH0 = N3.frac (1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8372589e5237970b
  have hBridge7 : q11EdgeS003G021082P05AtanP6 = N3.frac (164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_78c03803d76faeaa
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4838446975 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4838446974 rfl
  have hBridge11 : q11EdgeS003G021082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-4838446975 : Int) * (1665912983641510513447975608699804611347882978749675662465386646695110440053883504196552956826837675239551332619457 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-8060431636313491028223054403787353304867215071185357491286771062907350855969631477882211459386118348578839545669830547792575 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanH0) = N3.frac (-8060431636313491028223054403787353304867215071185357491286771062907350855969631477882211459386118348578839545669830547792575) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G021082P05AtanDown) = N3.frac (4838446975) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4838446975) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4838446975 : Int) * (164615919143546269617174187693229186383578658861543717464056542432479796505515577086449596891542425215244293212890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (796485396016936039001750856492386984839337351643193143594219048961391013150727414769311365569852850366862474381923675537109375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G021082P05AtanDown) * q11EdgeS003G021082P05AtanP6) = N3.frac (796485396016936039001750856492386984839337351643193143594219048961391013150727414769311365569852850366862474381923675537109375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (796485396016936039001750856492386984839337351643193143594219048961391013150727414769311365569852850366862474381923675537109375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (796485396016936039001750856492386984839337351643193143594219048961391013150727414769311365569852850366862474381923675537109375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G021082P05AtanDown) * q11EdgeS003G021082P05AtanP6) / (13 : Rat)) = N3.frac (796485396016936039001750856492386984839337351643193143594219048961391013150727414769311365569852850366862474381923675537109375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-8060431636313491028223054403787353304867215071185357491286771062907350855969631477882211459386118348578839545669830547792575 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (796485396016936039001750856492386984839337351643193143594219048961391013150727414769311365569852850366862474381923675537109375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanH0) - (((-q11EdgeS003G021082P05AtanDown) * q11EdgeS003G021082P05AtanP6) / (13 : Rat))) = N3.frac (-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-8060431636313491028223054403787353304867215071185357491286771062907350855969631477882211459386118348578839545669830547792575 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (796485396016936039001750856492386984839337351643193143594219048961391013150727414769311365569852850366862474381923675537109375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-1979344234233025912632505496299988141831468890219808639809672328132173284387780452821822025919494692276365089960053567405645016799976189454552777525 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanH0) + (((-q11EdgeS003G021082P05AtanDown) * q11EdgeS003G021082P05AtanP6) / (13 : Rat))) = N3.frac (-1979344234233025912632505496299988141831468890219808639809672328132173284387780452821822025919494692276365089960053567405645016799976189454552777525) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38707575799 : Int) * 137438953472 - (-4838446975 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G021082P05AtanUp - q11EdgeS003G021082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1979344234233025912632505496299988141831468890219808639809672328132173284387780452821822025919494692276365089960053567405645016799976189454552777525 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanH0) + (((-q11EdgeS003G021082P05AtanDown) * q11EdgeS003G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P05AtanUp - q11EdgeS003G021082P05AtanDown)) = N3.frac (-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G021082P05AtanSeries.lo = N3.frac (-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_755369b2da3b872a
  have hBridge53 : q11EdgeS003G021082P05AtanSeries.hi = N3.frac (-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b5cb50de9631ac42
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanH0) - (((-q11EdgeS003G021082P05AtanDown) * q11EdgeS003G021082P05AtanP6) / (13 : Rat))) = q11EdgeS003G021082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G021082P05AtanDown * q11EdgeS003G021082P05AtanH0) + (((-q11EdgeS003G021082P05AtanDown) * q11EdgeS003G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P05AtanUp - q11EdgeS003G021082P05AtanDown)) = q11EdgeS003G021082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_887385bd0ec5c6e5 : q11EdgeS003G021082P05AtanShifted.lo = N3.frac (5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4fb6c6ac85233a5 : q11EdgeS003G021082P05AtanShifted.hi = N3.frac (5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanShifted_exact : atanS q11EdgeS003G021082P05AtanReduced = q11EdgeS003G021082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P05AtanReduced q11EdgeS003G021082P05AtanRatio q11EdgeS003G021082P05AtanIndex q11EdgeS003G021082P05AtanSeries q11EdgeS003G021082P05AtanShifted
    q11EdgeS003G021082P05AtanIndex_exact q11EdgeS003G021082P05AtanRatio_exact q11EdgeS003G021082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P05AtanSeries.lo = N3.frac (-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_755369b2da3b872a
  have hBridge9 : q11EdgeS003G021082P05AtanSeries.hi = N3.frac (-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b5cb50de9631ac42
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-1979344234233025913736434255179461491887895577318257000796993897509638981409368054682309970146402889146630642639869618014116406293322403748986371275 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P05AtanSeries.lo) = N3.frac (5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-1979344234181868958982668601948747062259101446079246491228171949967517462478261864176403261144138011214800277755858961490403985573388586125863797557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P05AtanSeries.hi) = N3.frac (5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P05AtanShifted.lo = N3.frac (5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_887385bd0ec5c6e5
  have hBridge21 : q11EdgeS003G021082P05AtanShifted.hi = N3.frac (5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4fb6c6ac85233a5
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P05AtanSeries.lo) = q11EdgeS003G021082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P05AtanSeries.hi) = q11EdgeS003G021082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e55b888f2e30af7b : q11EdgeS003G021082P05AtanPositive.lo = N3.frac (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74ab6effd840ac35 : q11EdgeS003G021082P05AtanPositive.hi = N3.frac (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P05AtanPositive_exact : atanP q11EdgeS003G021082P05AtanMagnitude = q11EdgeS003G021082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P05AtanMagnitude q11EdgeS003G021082P05AtanReduced q11EdgeS003G021082P05AtanShifted q11EdgeS003G021082P05AtanPositive
    q11EdgeS003G021082P05AtanReduced_exact q11EdgeS003G021082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P05AtanMagnitude = N3.frac (3777901365362654153773) (804397267925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (804397267925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804397267924999999999 rfl
  have hInt7 : (1 : Int) * 804397267925000000000 < (3777901365362654153773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2973504097437654153772 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P05AtanShifted.lo = N3.frac (5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_887385bd0ec5c6e5
  have hBridge24 : q11EdgeS003G021082P05AtanShifted.hi = N3.frac (5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4fb6c6ac85233a5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (5626742188700751501207674023151332401031048297097819800877238186830306210777656968045519644793324244980085489197091116619689872432020530562652623776670159486494791 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P05AtanShifted.hi) = N3.frac (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (5626742188676357964226920609002094994453527273818707437747251218689133601771029517721000198905580318064685119736982048132318454428068110000965661186653397397100473 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P05AtanShifted.lo) = N3.frac (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P05AtanPositive.lo = N3.frac (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e55b888f2e30af7b
  have hBridge46 : q11EdgeS003G021082P05AtanPositive.hi = N3.frac (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_74ab6effd840ac35
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P05AtanShifted.hi) = q11EdgeS003G021082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P05AtanShifted.lo) = q11EdgeS003G021082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P05AtanValue_exact : atanI q11EdgeS003G021082P05AtanArgument = q11EdgeS003G021082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P05AtanArgument q11EdgeS003G021082P05AtanMagnitude q11EdgeS003G021082P05AtanPositive q11EdgeS003G021082P05AtanValue
    q11EdgeS003G021082P05AtanMagnitude_exact q11EdgeS003G021082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P05AtanArgument = N3.frac (3777901365362654153773) (804397267925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (804397267925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804397267924999999999 rfl
  have hInt7 : (0 : Int) * 804397267925000000000 ≤ (3777901365362654153773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3777901365362654153773 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P05AtanPositive.lo = N3.frac (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e55b888f2e30af7b
  have hBridge10 : q11EdgeS003G021082P05AtanPositive.hi = N3.frac (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_74ab6effd840ac35
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1496443534510 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5082542565364867531005329961084942503260431106365091079304578066733373875202130814139642433457723398718139753507949673182036824422145971430120536928423523337109504 rfl
  have hInt13 : (36503549830692225097935635822716799081188553185717097594362993096907464424174340035706458159883624320425163804488852539999928715178094998328210022406079552217241529 : Int) * 1099511627776 < ((1496443534510 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21738434349800818134618153165752440050306616649132579187886493490564307928527182532402561166947968862194641792581940106543124549569541958032663463071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P05AtanPositive.lo) = N3.frac (1496443534510) 1099511627776 := root129_rdn_cert (1496443534510 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1496443534512 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5082543350571300572161048464110559279770610727924039394691108245972298025680119719644878608779171314462031157328564489005857582476413820983291079050480458705928191 rfl
  have hInt17 : (36503549830716618635050494121441864916094191624630396870260815303826125384516922843817466014790014814073275191950990069791864040912496867788522791866054753953949767 : Int) * 1099511627776 ≤ (1496443534512 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21738433564594385093462434662726823273796437027573630872499963311325383778049193626897324991626520946450750388761325290719303791515274108479492920949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS003G021082P05AtanPositive.hi) = N3.frac (1496443534512) 1099511627776 := root129_rup_cert (1496443534512 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P05AtanValue.lo = N3.frac (748221767255) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G021082P05AtanValue.hi = N3.frac (93527720907) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1496443534510 : Int) * 549755813888 = (748221767255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P05AtanPositive.lo) = q11EdgeS003G021082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1496443534512 : Int) * 68719476736 = (93527720907 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P05AtanPositive.hi) = q11EdgeS003G021082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P05 : EV := ⟨⟨((-480199614495 : Rat) / 1099511627776), ((-120049903623 : Rat) / 274877906944)⟩, ⟨((228422076979 : Rat) / 549755813888), ((913688307917 : Rat) / 2199023255552)⟩, ⟨((748221767255 : Rat) / 549755813888), ((93527720907 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G021082P05AtU_exact : edge q11EdgeS003G021082P05U q11EdgeS003G021082Y = q11EdgeS003G021082P05 := by
  refine q11Edge082_exact q11EdgeS003G021082P05U q11EdgeS003G021082Y q11EdgeS003G021082P05LogArgument q11EdgeS003G021082P05AtanArgument q11EdgeS003G021082P05LogValue q11EdgeS003G021082P05AtanValue q11EdgeS003G021082P05
    q11EdgeS003G021082P05LogArgument_exact q11EdgeS003G021082P05AtanArgument_exact q11EdgeS003G021082P05LogValue_exact q11EdgeS003G021082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P05U = N3.frac (3777901365362654153773) (2549354891374703322500) := rfl
  have hBridge5 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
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
  have hInt17 : 0 < (2549354891374703322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2549354891374703322499 rfl
  have hInt18 : (0 : Int) * 2549354891374703322500 ≤ (3777901365362654153773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3777901365362654153773 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P05LogValue.lo = N3.frac (228422076979) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G021082P05LogValue.hi = N3.frac (913688307917) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (228422076979 : Int) * (549755813888 : Int) = (228422076979 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.lo) = N3.frac (228422076979) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (913688307917 : Int) * (2199023255552 : Int) = (913688307917 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.hi) = N3.frac (913688307917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P05AtanValue.lo = N3.frac (748221767255) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G021082P05AtanValue.hi = N3.frac (93527720907) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((228422076979 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-321333736909 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.lo) - (1 : Rat)) = N3.frac (-321333736909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3777901365362654153773 : Int) * (-321333736909 : Int) * (1401522673197053856235525242880000 : Int) = (-1213967163405594995222449211707657 : Int) * 2549354891374703322500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1213967163405594995222449211707657) (1401522673197053856235525242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (748221767255 : Int) * (4379758353740793300736016384 : Int) = (1880836079318553833737109375 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P05AtanValue.lo) = N3.frac (1880836079318553833737109375) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1213967163405594995222449211707657 : Int) * 4379758353740793300736016384 + (1880836079318553833737109375 : Int) * 1401522673197053856235525242880000) * (1401522673197053856235525242880000 : Int) = (-612099618023657768426574211707657 : Int) * 1401522673197053856235525242880000 * 4379758353740793300736016384 := rfl
  have hBridge57 : ((q11EdgeS003G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P05AtanValue.lo)) = N3.frac (-612099618023657768426574211707657) (1401522673197053856235525242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((913688307917 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1285334947635 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1285334947635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2549354891374703322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1121218138557643084988420194304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3777901365362654153773 : Int) * (-1285334947635 : Int) * (1121218138557643084988420194304000 : Int) = (-971173730723720415904886838535371 : Int) * 2549354891374703322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.hi) - (1 : Rat))) = N3.frac (-971173730723720415904886838535371) (1121218138557643084988420194304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (547469794217599162592002048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (93527720907 : Int) * (547469794217599162592002048 : Int) = (235104509915133446899921875 : Int) * 1019741956549881329 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P05AtanValue.hi) = N3.frac (235104509915133446899921875) (547469794217599162592002048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1121218138557643084988420194304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (547469794217599162592002048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1121218138557643084988420194304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-971173730723720415904886838535371 : Int) * 547469794217599162592002048 + (235104509915133446899921875 : Int) * 1121218138557643084988420194304000) * (1121218138557643084988420194304000 : Int) = (-489679694417527116653846838535371 : Int) * 1121218138557643084988420194304000 * 547469794217599162592002048 := rfl
  have hBridge77 : ((q11EdgeS003G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P05AtanValue.hi)) = N3.frac (-489679694417527116653846838535371) (1121218138557643084988420194304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1401522673197053856235525242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-480199614495 : Int) * 1401522673197053856235525242880000 ≤ (-612099618023657768426574211707657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 967349893802103704867258832519168 rfl
  have hInt80 : (-612099618023657768426574211707657 : Int) * 1099511627776 < ((-480199614495 : Int)+1) * 1401522673197053856235525242880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434172779394950151368266410360831 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P05AtanValue.lo))) = N3.frac (-480199614495) 1099511627776 := root129_rdn_cert (-480199614495 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1121218138557643084988420194304000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-480199614492 : Int)-1) * 1121218138557643084988420194304000 < (-489679694417527116653846838535371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69768253435636903659742485807103 rfl
  have hInt84 : (-489679694417527116653846838535371 : Int) * 1099511627776 ≤ (-480199614492 : Int) * 1121218138557643084988420194304000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1051449885122006181328677708496896 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P05AtanValue.hi))) = N3.frac (-480199614492) 1099511627776 := root129_rup_cert (-480199614492 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P05.g.lo = N3.frac (-480199614495) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-480199614495 : Int) * 1099511627776 = (-480199614495 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P05AtanValue.lo))) = q11EdgeS003G021082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P05.g.hi = N3.frac (-120049903623) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-480199614492 : Int) * 274877906944 = (-120049903623 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P05AtanValue.hi))) = q11EdgeS003G021082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P05.l.lo = N3.frac (228422076979) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (228422076979 : Int) * 549755813888 = (228422076979 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.lo) = q11EdgeS003G021082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P05.l.hi = N3.frac (913688307917) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (913688307917 : Int) * 2199023255552 = (913688307917 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P05LogValue.hi) = q11EdgeS003G021082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P05.a.lo = N3.frac (748221767255) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (748221767255 : Int) * 549755813888 = (748221767255 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G021082P05AtanValue.lo = q11EdgeS003G021082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P05.a.hi = N3.frac (93527720907) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (93527720907 : Int) * 68719476736 = (93527720907 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G021082P05AtanValue.hi = q11EdgeS003G021082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P05_exact : edge (q11EdgeS003G021082X - pinnedEdge 5) q11EdgeS003G021082Y = q11EdgeS003G021082P05 := by
  rw [q11EdgeS003G021082P05U_exact]
  exact q11EdgeS003G021082P05AtU_exact

end Li2Lean.P0.Q11Data
end
