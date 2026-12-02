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
def q11EdgeS000G036082P05U : Rat := ((153059610167516265413 : Rat) / 100078413804607622500)
def q11EdgeS000G036082P05LogArgument : Rat := ((23468365247906331848827237037918660060569 : Rat) / 10015688909646277542399611185102506250000)
def q11EdgeS000G036082P05AtanArgument : Rat := ((153059610167516265413 : Rat) / 6412564485000000000)
theorem q11EdgeS000G036082P05U_exact : q11EdgeS000G036082X - pinnedEdge 5 = q11EdgeS000G036082P05U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (28 : Int) * 200156827609215245000) * (100078413804607622500 : Int) = (153059610167516265413 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 5) = N3.frac (153059610167516265413) (100078413804607622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P05U = N3.frac (153059610167516265413) (100078413804607622500) := rfl
  have hInt9 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (153059610167516265413 : Int) * 100078413804607622500 = (153059610167516265413 : Int) * 100078413804607622500 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 5) = q11EdgeS000G036082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P05LogArgument_exact : q11EdgeS000G036082P05U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P05LogArgument := by
  have hBridge1 : q11EdgeS000G036082P05U = N3.frac (153059610167516265413) (100078413804607622500) := rfl
  have hInt2 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153059610167516265413 : Int) * (153059610167516265413 : Int) * (10015688909646277542399611185102506250000 : Int) = (23427244264632048533602237037918660060569 : Int) * 100078413804607622500 * 100078413804607622500 := rfl
  have hBridge6 : (q11EdgeS000G036082P05U * q11EdgeS000G036082P05U) = N3.frac (23427244264632048533602237037918660060569) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05U ^ 2) = (q11EdgeS000G036082P05U * q11EdgeS000G036082P05U) := pow_two q11EdgeS000G036082P05U
  have hBridge8 : (q11EdgeS000G036082P05U ^ 2) = N3.frac (23427244264632048533602237037918660060569) (10015688909646277542399611185102506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23427244264632048533602237037918660060569 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 10015688909646277542399611185102506250000) * (10015688909646277542399611185102506250000 : Int) = (23468365247906331848827237037918660060569 : Int) * 10015688909646277542399611185102506250000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P05U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (23468365247906331848827237037918660060569) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P05LogArgument = N3.frac (23468365247906331848827237037918660060569) (10015688909646277542399611185102506250000) := rfl
  have hInt23 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23468365247906331848827237037918660060569 : Int) * 10015688909646277542399611185102506250000 = (23468365247906331848827237037918660060569 : Int) * 10015688909646277542399611185102506250000 := rfl
  have hBridge26 : ((q11EdgeS000G036082P05U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P05AtanArgument_exact : q11EdgeS000G036082P05U / q11EdgeS000G036082Y = q11EdgeS000G036082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P05U = N3.frac (153059610167516265413) (100078413804607622500) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153059610167516265413 : Int) * 40031365521843049 * (6412564485000000000 : Int) = (153059610167516265413 : Int) * 100078413804607622500 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P05U / q11EdgeS000G036082Y) = N3.frac (153059610167516265413) (6412564485000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P05AtanArgument = N3.frac (153059610167516265413) (6412564485000000000) := rfl
  have hInt10 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (153059610167516265413 : Int) * 6412564485000000000 = (153059610167516265413 : Int) * 6412564485000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P05U / q11EdgeS000G036082Y) = q11EdgeS000G036082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P05LogK : Int := 1
def q11EdgeS000G036082P05LogDown : Rat := ((322041507925 : Rat) / 274877906944)
def q11EdgeS000G036082P05LogUp : Rat := ((1288166031701 : Rat) / 1099511627776)
def q11EdgeS000G036082P05LogY : Rat := ((47163600981 : Rat) / 596919414869)
theorem q11EdgeS000G036082P05LogK_exact : logRed q11EdgeS000G036082P05LogArgument = q11EdgeS000G036082P05LogK := by
  have hBridge1 : q11EdgeS000G036082P05LogArgument = N3.frac (23468365247906331848827237037918660060569) (10015688909646277542399611185102506250000) := rfl
  have hInt2 : (10015688909646277542399611185102506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3087998422223952186798276252988264311529 : Int) * 23468365247906331848827237037918660060569 + (-7235675499856315344667014202159530227556 : Int) * 10015688909646277542399611185102506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P05LogArgument.num = (23468365247906331848827237037918660060569 : Int) ∧ q11EdgeS000G036082P05LogArgument.den = (10015688909646277542399611185102506250000 : Nat) := N3.canonical hInt2 (3087998422223952186798276252988264311529) (-7235675499856315344667014202159530227556) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23468365247906331848827237037918660060569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23468365247906331848827237037918660060569 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23468365247906331848827237037918660060569 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10015688909646277542399611185102506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10015688909646277542399611185102506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10015688909646277542399611185102506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23468365247906331848827237037918660060569 : Int) * 1 * (40062755638585110169598444740410025000000 : Int) = (23468365247906331848827237037918660060569 : Int) * 10015688909646277542399611185102506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P05LogArgument / pow2z (2 : Int)) = N3.frac (23468365247906331848827237037918660060569) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23468365247906331848827237037918660060569 : Int) * 3 ≤ (4 : Int) * 40062755638585110169598444740410025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89845926810621445131912067847884119818293 rfl
  have hBridge42 : (q11EdgeS000G036082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23468365247906331848827237037918660060569 : Int) * 3 < (2 : Int) * 40062755638585110169598444740410025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9720415533451224792715178367064069818292 rfl
  have hBridge46 : (q11EdgeS000G036082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23468365247906331848827237037918660060569 : Int) - (Nat.log2 10015688909646277542399611185102506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G036082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS000G036082P05LogDown_exact : rdn (q11EdgeS000G036082P05LogArgument / pow2z q11EdgeS000G036082P05LogK) = q11EdgeS000G036082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogArgument = N3.frac (23468365247906331848827237037918660060569) (10015688909646277542399611185102506250000) := rfl
  have hInt10 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20031377819292555084799222370205012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23468365247906331848827237037918660060569 : Int) * 1 * (20031377819292555084799222370205012500000 : Int) = (23468365247906331848827237037918660060569 : Int) * 10015688909646277542399611185102506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P05LogArgument / pow2z q11EdgeS000G036082P05LogK) = N3.frac (23468365247906331848827237037918660060569) (20031377819292555084799222370205012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20031377819292555084799222370205012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288166031700 : Int) * 20031377819292555084799222370205012500000 ≤ (23468365247906331848827237037918660060569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5710322141795680293683290707123692764544 rfl
  have hInt18 : (23468365247906331848827237037918660060569 : Int) * 1099511627776 < ((1288166031700 : Int)+1) * 20031377819292555084799222370205012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14321055677496874791115931663081319735455 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P05LogArgument / pow2z q11EdgeS000G036082P05LogK)) = N3.frac (1288166031700) 1099511627776 := root129_rdn_cert (1288166031700 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P05LogDown = N3.frac (322041507925) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288166031700 : Int) * 274877906944 = (322041507925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P05LogArgument / pow2z q11EdgeS000G036082P05LogK)) = q11EdgeS000G036082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P05LogUp_exact : rup (q11EdgeS000G036082P05LogArgument / pow2z q11EdgeS000G036082P05LogK) = q11EdgeS000G036082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogArgument = N3.frac (23468365247906331848827237037918660060569) (10015688909646277542399611185102506250000) := rfl
  have hInt10 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20031377819292555084799222370205012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23468365247906331848827237037918660060569 : Int) * 1 * (20031377819292555084799222370205012500000 : Int) = (23468365247906331848827237037918660060569 : Int) * 10015688909646277542399611185102506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P05LogArgument / pow2z q11EdgeS000G036082P05LogK) = N3.frac (23468365247906331848827237037918660060569) (20031377819292555084799222370205012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20031377819292555084799222370205012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288166031701 : Int)-1) * 20031377819292555084799222370205012500000 < (23468365247906331848827237037918660060569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5710322141795680293683290707123692764543 rfl
  have hInt18 : (23468365247906331848827237037918660060569 : Int) * 1099511627776 ≤ (1288166031701 : Int) * 20031377819292555084799222370205012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14321055677496874791115931663081319735456 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P05LogArgument / pow2z q11EdgeS000G036082P05LogK)) = N3.frac (1288166031701) 1099511627776 := root129_rup_cert (1288166031701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P05LogUp = N3.frac (1288166031701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288166031701 : Int) * 1099511627776 = (1288166031701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P05LogArgument / pow2z q11EdgeS000G036082P05LogK)) = q11EdgeS000G036082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P05LogY_exact : logCoordinate q11EdgeS000G036082P05LogDown = q11EdgeS000G036082P05LogY := by
  have hBridge1 : q11EdgeS000G036082P05LogDown = N3.frac (322041507925) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((322041507925 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (47163600981 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P05LogDown - (1 : Rat)) = N3.frac (47163600981) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((322041507925 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (596919414869 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P05LogDown + (1 : Rat)) = N3.frac (596919414869) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47163600981 : Int) * 274877906944 * (596919414869 : Int) = (47163600981 : Int) * 274877906944 * (596919414869 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P05LogDown - (1 : Rat)) / (q11EdgeS000G036082P05LogDown + (1 : Rat))) = N3.frac (47163600981) (596919414869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P05LogDown = ((q11EdgeS000G036082P05LogDown - (1 : Rat)) / (q11EdgeS000G036082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P05LogDown = N3.frac (47163600981) (596919414869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt23 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47163600981 : Int) * 596919414869 = (47163600981 : Int) * 596919414869 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P05LogDown = q11EdgeS000G036082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P05LogH0 : Rat := ((316538058286008406217282965285193716328265232724877840461550624644910923786557293483238827614191134021105238633353209716 : Rat) / 315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055)
def q11EdgeS000G036082P05LogH1 : Rat := ((889855090003910093629097502521791159056960255387353171700666068197159546034845700684409994270903 : Rat) / 2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765)
def q11EdgeS000G036082P05LogH2 : Rat := ((499837242321961418176026104151312875232298947254926547503211700016497056 : Rat) / 2488037472890461502566221662284955782609808723606889620898347204373485455)
def q11EdgeS000G036082P05LogH3 : Rat := ((1403362463246562330227180841629403150949164669191 : Rat) / 9775827814344338162458208727054222573559902873917)
def q11EdgeS000G036082P05LogH4 : Rat := ((3939460313640497578620020 : Rat) / 35274965996907384490428939)
def q11EdgeS000G036082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P05LogP1 : Rat := ((2224405257494984162361 : Rat) / 356312787847549338287161)
def q11EdgeS000G036082P05LogP2 : Rat := ((4947978749571326795020109184542220809094321 : Rat) / 126958802783692703408548165286418474981297439921)
def q11EdgeS000G036082P05LogP3 : Rat := ((11006309944519916936044283672266122597065594977673753171227051881 : Rat) / 45237044961644754592113121132453741501996522247397993107242676443154281)
def q11EdgeS000G036082P05LogP4 : Rat := ((24482493706209430682313972852257205570238117982556141631593806554503028098860274451041 : Rat) / 16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241)
def q11EdgeS000G036082P05LogP5 : Rat := ((54458987716680117792392827607840086936047979289495013923862463563648132916299663053510788770464098489467801 : Rat) / 5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801)
def q11EdgeS000G036082P05LogP6 : Rat := ((121138858594838017022746736433224600067213148764256961851845227089738954314073965564474251687445484309562512564662081858665638161 : Rat) / 2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961)
theorem q11EdgeS000G036082P05LogH6_exact : hsum (q11EdgeS000G036082P05LogY ^ 2) 6 0 = q11EdgeS000G036082P05LogH6 := by
  have hBridge1 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt2 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge6 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge8 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P05LogH5_exact : hsum (q11EdgeS000G036082P05LogY ^ 2) 5 1 = q11EdgeS000G036082P05LogH5 := by
  have hBridge1 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt2 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge6 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge8 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224405257494984162361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 356312787847549338287161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH6)) = q11EdgeS000G036082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 5 0 q11EdgeS000G036082P05LogH6 q11EdgeS000G036082P05LogH5 q11EdgeS000G036082P05LogH6_exact hBridge32
theorem q11EdgeS000G036082P05LogH4_exact : hsum (q11EdgeS000G036082P05LogY ^ 2) 4 2 = q11EdgeS000G036082P05LogH4 := by
  have hBridge1 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt2 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge6 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge8 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogH4 = N3.frac (3939460313640497578620020) (35274965996907384490428939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3919440666323042721158771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224405257494984162361 : Int) * (1 : Int) * (3919440666323042721158771 : Int) = (2224405257494984162361 : Int) * 356312787847549338287161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH5) = N3.frac (2224405257494984162361) (3919440666323042721158771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3919440666323042721158771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35274965996907384490428939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3919440666323042721158771 + (2224405257494984162361 : Int) * 9) * (35274965996907384490428939 : Int) = (3939460313640497578620020 : Int) * 9 * 3919440666323042721158771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH5)) = N3.frac (3939460313640497578620020) (35274965996907384490428939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35274965996907384490428939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35274965996907384490428939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3939460313640497578620020 : Int) * 35274965996907384490428939 = (3939460313640497578620020 : Int) * 35274965996907384490428939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH5)) = q11EdgeS000G036082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 4 1 q11EdgeS000G036082P05LogH5 q11EdgeS000G036082P05LogH4 q11EdgeS000G036082P05LogH5_exact hBridge32
theorem q11EdgeS000G036082P05LogH3_exact : hsum (q11EdgeS000G036082P05LogY ^ 2) 3 3 = q11EdgeS000G036082P05LogH3 := by
  have hBridge1 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt2 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge6 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge8 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogH3 = N3.frac (1403362463246562330227180841629403150949164669191) (9775827814344338162458208727054222573559902873917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P05LogH4 = N3.frac (3939460313640497578620020) (35274965996907384490428939) := rfl
  have hInt19 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35274965996907384490428939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1396546830620619737494029818150603224794271839131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224405257494984162361 : Int) * (3939460313640497578620020 : Int) * (1396546830620619737494029818150603224794271839131 : Int) = (973661803706084676164431925542846593556118580 : Int) * 356312787847549338287161 * 35274965996907384490428939 := rfl
  have hBridge23 : ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH4) = N3.frac (973661803706084676164431925542846593556118580) (1396546830620619737494029818150603224794271839131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1396546830620619737494029818150603224794271839131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9775827814344338162458208727054222573559902873917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1396546830620619737494029818150603224794271839131 + (973661803706084676164431925542846593556118580 : Int) * 7) * (9775827814344338162458208727054222573559902873917 : Int) = (1403362463246562330227180841629403150949164669191 : Int) * 7 * 1396546830620619737494029818150603224794271839131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH4)) = N3.frac (1403362463246562330227180841629403150949164669191) (9775827814344338162458208727054222573559902873917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9775827814344338162458208727054222573559902873917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9775827814344338162458208727054222573559902873917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1403362463246562330227180841629403150949164669191 : Int) * 9775827814344338162458208727054222573559902873917 = (1403362463246562330227180841629403150949164669191 : Int) * 9775827814344338162458208727054222573559902873917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH4)) = q11EdgeS000G036082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 3 2 q11EdgeS000G036082P05LogH4 q11EdgeS000G036082P05LogH3 q11EdgeS000G036082P05LogH4_exact hBridge32
theorem q11EdgeS000G036082P05LogH2_exact : hsum (q11EdgeS000G036082P05LogY ^ 2) 2 4 = q11EdgeS000G036082P05LogH2 := by
  have hBridge1 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt2 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge6 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge8 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogH2 = N3.frac (499837242321961418176026104151312875232298947254926547503211700016497056) (2488037472890461502566221662284955782609808723606889620898347204373485455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P05LogH3 = N3.frac (1403362463246562330227180841629403150949164669191) (9775827814344338162458208727054222573559902873917) := rfl
  have hInt19 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9775827814344338162458208727054222573559902873917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (497607494578092300513244332456991156521961744721377924179669440874697091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224405257494984162361 : Int) * (1403362463246562330227180841629403150949164669191 : Int) * (497607494578092300513244332456991156521961744721377924179669440874697091 : Int) = (445949548773823532556354338864343742067440506709724664708451828359993 : Int) * 356312787847549338287161 * 9775827814344338162458208727054222573559902873917 := rfl
  have hBridge23 : ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH3) = N3.frac (445949548773823532556354338864343742067440506709724664708451828359993) (497607494578092300513244332456991156521961744721377924179669440874697091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (497607494578092300513244332456991156521961744721377924179669440874697091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2488037472890461502566221662284955782609808723606889620898347204373485455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 497607494578092300513244332456991156521961744721377924179669440874697091 + (445949548773823532556354338864343742067440506709724664708451828359993 : Int) * 5) * (2488037472890461502566221662284955782609808723606889620898347204373485455 : Int) = (499837242321961418176026104151312875232298947254926547503211700016497056 : Int) * 5 * 497607494578092300513244332456991156521961744721377924179669440874697091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH3)) = N3.frac (499837242321961418176026104151312875232298947254926547503211700016497056) (2488037472890461502566221662284955782609808723606889620898347204373485455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2488037472890461502566221662284955782609808723606889620898347204373485455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2488037472890461502566221662284955782609808723606889620898347204373485455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (499837242321961418176026104151312875232298947254926547503211700016497056 : Int) * 2488037472890461502566221662284955782609808723606889620898347204373485455 = (499837242321961418176026104151312875232298947254926547503211700016497056 : Int) * 2488037472890461502566221662284955782609808723606889620898347204373485455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH3)) = q11EdgeS000G036082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 2 3 q11EdgeS000G036082P05LogH3 q11EdgeS000G036082P05LogH2 q11EdgeS000G036082P05LogH3_exact hBridge32
theorem q11EdgeS000G036082P05LogH1_exact : hsum (q11EdgeS000G036082P05LogY ^ 2) 1 5 = q11EdgeS000G036082P05LogH1 := by
  have hBridge1 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt2 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge6 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge8 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogH1 = N3.frac (889855090003910093629097502521791159056960255387353171700666068197159546034845700684409994270903) (2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P05LogH2 = N3.frac (499837242321961418176026104151312875232298947254926547503211700016497056) (2488037472890461502566221662284955782609808723606889620898347204373485455) := rfl
  have hInt19 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2488037472890461502566221662284955782609808723606889620898347204373485455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (886519568234771797477549014315709669642759699518909016713323089395118360162701668692973246743255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224405257494984162361 : Int) * (499837242321961418176026104151312875232298947254926547503211700016497056 : Int) * (886519568234771797477549014315709669642759699518909016713323089395118360162701668692973246743255 : Int) = (1111840589712765383849496068693829804733518622814718329114326267347061957381343997145582509216 : Int) * 356312787847549338287161 * 2488037472890461502566221662284955782609808723606889620898347204373485455 := rfl
  have hBridge23 : ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH2) = N3.frac (1111840589712765383849496068693829804733518622814718329114326267347061957381343997145582509216) (886519568234771797477549014315709669642759699518909016713323089395118360162701668692973246743255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (886519568234771797477549014315709669642759699518909016713323089395118360162701668692973246743255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 886519568234771797477549014315709669642759699518909016713323089395118360162701668692973246743255 + (1111840589712765383849496068693829804733518622814718329114326267347061957381343997145582509216 : Int) * 3) * (2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765 : Int) = (889855090003910093629097502521791159056960255387353171700666068197159546034845700684409994270903 : Int) * 3 * 886519568234771797477549014315709669642759699518909016713323089395118360162701668692973246743255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH2)) = N3.frac (889855090003910093629097502521791159056960255387353171700666068197159546034845700684409994270903) (2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (889855090003910093629097502521791159056960255387353171700666068197159546034845700684409994270903 : Int) * 2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765 = (889855090003910093629097502521791159056960255387353171700666068197159546034845700684409994270903 : Int) * 2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH2)) = q11EdgeS000G036082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 1 4 q11EdgeS000G036082P05LogH2 q11EdgeS000G036082P05LogH1 q11EdgeS000G036082P05LogH2_exact hBridge32
theorem q11EdgeS000G036082P05LogH0_exact : hsum (q11EdgeS000G036082P05LogY ^ 2) 0 6 = q11EdgeS000G036082P05LogH0 := by
  have hBridge1 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt2 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge6 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge8 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P05LogH0 = N3.frac (316538058286008406217282965285193716328265232724877840461550624644910923786557293483238827614191134021105238633353209716) (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P05LogH1 = N3.frac (889855090003910093629097502521791159056960255387353171700666068197159546034845700684409994270903) (2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765) := rfl
  have hInt19 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224405257494984162361 : Int) * (889855090003910093629097502521791159056960255387353171700666068197159546034845700684409994270903 : Int) * (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 : Int) = (659799446871123313057394798228264973721523812179625252382120959928804336753330200359927735756897106920916910123360661 : Int) * 356312787847549338287161 * 2659558704704315392432647042947129008928279098556727050139969268185355080488105006078919740229765 := rfl
  have hBridge23 : ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH1) = N3.frac (659799446871123313057394798228264973721523812179625252382120959928804336753330200359927735756897106920916910123360661) (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 + (659799446871123313057394798228264973721523812179625252382120959928804336753330200359927735756897106920916910123360661 : Int) * 1) * (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 : Int) = (316538058286008406217282965285193716328265232724877840461550624644910923786557293483238827614191134021105238633353209716 : Int) * 1 * 315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH1)) = N3.frac (316538058286008406217282965285193716328265232724877840461550624644910923786557293483238827614191134021105238633353209716) (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316538058286008406217282965285193716328265232724877840461550624644910923786557293483238827614191134021105238633353209716 : Int) * 315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 = (316538058286008406217282965285193716328265232724877840461550624644910923786557293483238827614191134021105238633353209716 : Int) * 315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P05LogY ^ 2) * q11EdgeS000G036082P05LogH1)) = q11EdgeS000G036082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 0 5 q11EdgeS000G036082P05LogH1 q11EdgeS000G036082P05LogH0 q11EdgeS000G036082P05LogH1_exact hBridge32
theorem q11EdgeS000G036082P05LogP0_exact : (q11EdgeS000G036082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P05LogP0 := by
  have hBridge1 : q11EdgeS000G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P05LogP1_exact : (q11EdgeS000G036082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P05LogP1 := by
  have hBridge1 : q11EdgeS000G036082P05LogP1 = N3.frac (2224405257494984162361) (356312787847549338287161) := rfl
  have hBridge2 : q11EdgeS000G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt4 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge8 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge10 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2224405257494984162361 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 1 * 356312787847549338287161 := rfl
  have hBridge15 : (q11EdgeS000G036082P05LogP0 * (q11EdgeS000G036082P05LogY ^ 2)) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2224405257494984162361 : Int) * 356312787847549338287161 = (2224405257494984162361 : Int) * 356312787847549338287161 := rfl
  have hBridge19 : (q11EdgeS000G036082P05LogP0 * (q11EdgeS000G036082P05LogY ^ 2)) = q11EdgeS000G036082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 0 q11EdgeS000G036082P05LogP0 q11EdgeS000G036082P05LogP1 q11EdgeS000G036082P05LogP0_exact hBridge19
theorem q11EdgeS000G036082P05LogP2_exact : (q11EdgeS000G036082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P05LogP2 := by
  have hBridge1 : q11EdgeS000G036082P05LogP2 = N3.frac (4947978749571326795020109184542220809094321) (126958802783692703408548165286418474981297439921) := rfl
  have hBridge2 : q11EdgeS000G036082P05LogP1 = N3.frac (2224405257494984162361) (356312787847549338287161) := rfl
  have hBridge3 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt4 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge8 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge10 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge9.trans hBridge8
  have hInt11 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126958802783692703408548165286418474981297439921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2224405257494984162361 : Int) * (2224405257494984162361 : Int) * (126958802783692703408548165286418474981297439921 : Int) = (4947978749571326795020109184542220809094321 : Int) * 356312787847549338287161 * 356312787847549338287161 := rfl
  have hBridge15 : (q11EdgeS000G036082P05LogP1 * (q11EdgeS000G036082P05LogY ^ 2)) = N3.frac (4947978749571326795020109184542220809094321) (126958802783692703408548165286418474981297439921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126958802783692703408548165286418474981297439921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126958802783692703408548165286418474981297439921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4947978749571326795020109184542220809094321 : Int) * 126958802783692703408548165286418474981297439921 = (4947978749571326795020109184542220809094321 : Int) * 126958802783692703408548165286418474981297439921 := rfl
  have hBridge19 : (q11EdgeS000G036082P05LogP1 * (q11EdgeS000G036082P05LogY ^ 2)) = q11EdgeS000G036082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 1 q11EdgeS000G036082P05LogP1 q11EdgeS000G036082P05LogP2 q11EdgeS000G036082P05LogP1_exact hBridge19
theorem q11EdgeS000G036082P05LogP3_exact : (q11EdgeS000G036082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P05LogP3 := by
  have hBridge1 : q11EdgeS000G036082P05LogP3 = N3.frac (11006309944519916936044283672266122597065594977673753171227051881) (45237044961644754592113121132453741501996522247397993107242676443154281) := rfl
  have hBridge2 : q11EdgeS000G036082P05LogP2 = N3.frac (4947978749571326795020109184542220809094321) (126958802783692703408548165286418474981297439921) := rfl
  have hBridge3 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt4 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge8 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge10 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge9.trans hBridge8
  have hInt11 : (126958802783692703408548165286418474981297439921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45237044961644754592113121132453741501996522247397993107242676443154281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4947978749571326795020109184542220809094321 : Int) * (2224405257494984162361 : Int) * (45237044961644754592113121132453741501996522247397993107242676443154281 : Int) = (11006309944519916936044283672266122597065594977673753171227051881 : Int) * 126958802783692703408548165286418474981297439921 * 356312787847549338287161 := rfl
  have hBridge15 : (q11EdgeS000G036082P05LogP2 * (q11EdgeS000G036082P05LogY ^ 2)) = N3.frac (11006309944519916936044283672266122597065594977673753171227051881) (45237044961644754592113121132453741501996522247397993107242676443154281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45237044961644754592113121132453741501996522247397993107242676443154281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45237044961644754592113121132453741501996522247397993107242676443154281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11006309944519916936044283672266122597065594977673753171227051881 : Int) * 45237044961644754592113121132453741501996522247397993107242676443154281 = (11006309944519916936044283672266122597065594977673753171227051881 : Int) * 45237044961644754592113121132453741501996522247397993107242676443154281 := rfl
  have hBridge19 : (q11EdgeS000G036082P05LogP2 * (q11EdgeS000G036082P05LogY ^ 2)) = q11EdgeS000G036082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 2 q11EdgeS000G036082P05LogP2 q11EdgeS000G036082P05LogP3 q11EdgeS000G036082P05LogP2_exact hBridge19
theorem q11EdgeS000G036082P05LogP4_exact : (q11EdgeS000G036082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P05LogP4 := by
  have hBridge1 : q11EdgeS000G036082P05LogP4 = N3.frac (24482493706209430682313972852257205570238117982556141631593806554503028098860274451041) (16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241) := rfl
  have hBridge2 : q11EdgeS000G036082P05LogP3 = N3.frac (11006309944519916936044283672266122597065594977673753171227051881) (45237044961644754592113121132453741501996522247397993107242676443154281) := rfl
  have hBridge3 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt4 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge8 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge10 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge9.trans hBridge8
  have hInt11 : (45237044961644754592113121132453741501996522247397993107242676443154281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11006309944519916936044283672266122597065594977673753171227051881 : Int) * (2224405257494984162361 : Int) * (16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241 : Int) = (24482493706209430682313972852257205570238117982556141631593806554503028098860274451041 : Int) * 45237044961644754592113121132453741501996522247397993107242676443154281 * 356312787847549338287161 := rfl
  have hBridge15 : (q11EdgeS000G036082P05LogP3 * (q11EdgeS000G036082P05LogY ^ 2)) = N3.frac (24482493706209430682313972852257205570238117982556141631593806554503028098860274451041) (16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24482493706209430682313972852257205570238117982556141631593806554503028098860274451041 : Int) * 16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241 = (24482493706209430682313972852257205570238117982556141631593806554503028098860274451041 : Int) * 16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241 := rfl
  have hBridge19 : (q11EdgeS000G036082P05LogP3 * (q11EdgeS000G036082P05LogY ^ 2)) = q11EdgeS000G036082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 3 q11EdgeS000G036082P05LogP3 q11EdgeS000G036082P05LogP4 q11EdgeS000G036082P05LogP3_exact hBridge19
theorem q11EdgeS000G036082P05LogP5_exact : (q11EdgeS000G036082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P05LogP5 := by
  have hBridge1 : q11EdgeS000G036082P05LogP5 = N3.frac (54458987716680117792392827607840086936047979289495013923862463563648132916299663053510788770464098489467801) (5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801) := rfl
  have hBridge2 : q11EdgeS000G036082P05LogP4 = N3.frac (24482493706209430682313972852257205570238117982556141631593806554503028098860274451041) (16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241) := rfl
  have hBridge3 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt4 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge8 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge10 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge9.trans hBridge8
  have hInt11 : (16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24482493706209430682313972852257205570238117982556141631593806554503028098860274451041 : Int) * (2224405257494984162361 : Int) * (5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801 : Int) = (54458987716680117792392827607840086936047979289495013923862463563648132916299663053510788770464098489467801 : Int) * 16118537604268578135955436623921993993504721809434709394787692534456697457503666703508604486241 * 356312787847549338287161 := rfl
  have hBridge15 : (q11EdgeS000G036082P05LogP4 * (q11EdgeS000G036082P05LogY ^ 2)) = N3.frac (54458987716680117792392827607840086936047979289495013923862463563648132916299663053510788770464098489467801) (5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54458987716680117792392827607840086936047979289495013923862463563648132916299663053510788770464098489467801 : Int) * 5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801 = (54458987716680117792392827607840086936047979289495013923862463563648132916299663053510788770464098489467801 : Int) * 5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801 := rfl
  have hBridge19 : (q11EdgeS000G036082P05LogP4 * (q11EdgeS000G036082P05LogY ^ 2)) = q11EdgeS000G036082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 4 q11EdgeS000G036082P05LogP4 q11EdgeS000G036082P05LogP5 q11EdgeS000G036082P05LogP4_exact hBridge19
theorem q11EdgeS000G036082P05LogP6_exact : (q11EdgeS000G036082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P05LogP6 := by
  have hBridge1 : q11EdgeS000G036082P05LogP6 = N3.frac (121138858594838017022746736433224600067213148764256961851845227089738954314073965564474251687445484309562512564662081858665638161) (2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961) := rfl
  have hBridge2 : q11EdgeS000G036082P05LogP5 = N3.frac (54458987716680117792392827607840086936047979289495013923862463563648132916299663053510788770464098489467801) (5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801) := rfl
  have hBridge3 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hInt4 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge8 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge10 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge9.trans hBridge8
  have hInt11 : (5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54458987716680117792392827607840086936047979289495013923862463563648132916299663053510788770464098489467801 : Int) * (2224405257494984162361 : Int) * (2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961 : Int) = (121138858594838017022746736433224600067213148764256961851845227089738954314073965564474251687445484309562512564662081858665638161 : Int) * 5743241069802496052804101281581190024628067434776331185621245521545129444541890241506889088698804307530624031331451801 * 356312787847549338287161 := rfl
  have hBridge15 : (q11EdgeS000G036082P05LogP5 * (q11EdgeS000G036082P05LogY ^ 2)) = N3.frac (121138858594838017022746736433224600067213148764256961851845227089738954314073965564474251687445484309562512564662081858665638161) (2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121138858594838017022746736433224600067213148764256961851845227089738954314073965564474251687445484309562512564662081858665638161 : Int) * 2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961 = (121138858594838017022746736433224600067213148764256961851845227089738954314073965564474251687445484309562512564662081858665638161 : Int) * 2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961 := rfl
  have hBridge19 : (q11EdgeS000G036082P05LogP5 * (q11EdgeS000G036082P05LogY ^ 2)) = q11EdgeS000G036082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05LogY ^ 2) 5 q11EdgeS000G036082P05LogP5 q11EdgeS000G036082P05LogP6 q11EdgeS000G036082P05LogP5_exact hBridge19
def q11EdgeS000G036082P05LogPositive : QI := ⟨((936234810829 : Rat) / 1099511627776), ((936234810831 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082P05LogPositive_exact : logPos q11EdgeS000G036082P05LogArgument q11EdgeS000G036082P05LogK = q11EdgeS000G036082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P05LogArgument q11EdgeS000G036082P05LogK q11EdgeS000G036082P05LogDown q11EdgeS000G036082P05LogUp q11EdgeS000G036082P05LogY q11EdgeS000G036082P05LogH0 q11EdgeS000G036082P05LogP6 q11EdgeS000G036082P05LogPositive
    q11EdgeS000G036082P05LogDown_exact q11EdgeS000G036082P05LogUp_exact q11EdgeS000G036082P05LogY_exact q11EdgeS000G036082P05LogH0_exact q11EdgeS000G036082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P05LogDown = N3.frac (322041507925) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G036082P05LogUp = N3.frac (1288166031701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P05LogY = N3.frac (47163600981) (596919414869) := rfl
  have hBridge7 : q11EdgeS000G036082P05LogH0 = N3.frac (316538058286008406217282965285193716328265232724877840461550624644910923786557293483238827614191134021105238633353209716) (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055) := rfl
  have hBridge8 : q11EdgeS000G036082P05LogP6 = N3.frac (121138858594838017022746736433224600067213148764256961851845227089738954314073965564474251687445484309562512564662081858665638161) (2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (322041507925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322041507924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (596919414869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596919414868 rfl
  have hInt15 : (0 : Int) * 596919414869 ≤ (47163600981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47163600981 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G036082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47163600981 : Int) * (316538058286008406217282965285193716328265232724877840461550624644910923786557293483238827614191134021105238633353209716 : Int) * (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 : Int) = (14929074676301821246043693360679351304194805848171241819497550533283883621757289801538787677121954858039301507512256541081036331396 : Int) * 596919414869 * 315878258839137282904225570486965451354543708912698215209168503684982119449803963282878899878434236914184321723229849055 := rfl
  have hBridge21 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0) = N3.frac (14929074676301821246043693360679351304194805848171241819497550533283883621757289801538787677121954858039301507512256541081036331396) (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14929074676301821246043693360679351304194805848171241819497550533283883621757289801538787677121954858039301507512256541081036331396 : Int) * (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 : Int) = (29858149352603642492087386721358702608389611696342483638995101066567767243514579603077575354243909716078603015024513082162072662792 : Int) * 1 * 188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) = N3.frac (29858149352603642492087386721358702608389611696342483638995101066567767243514579603077575354243909716078603015024513082162072662792) (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1221530062781221203901698903095033345280536858110446017445626736078367074520918720345375509555983073843825744770485932297101093099424299401906544657683109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47163600981 : Int) * (121138858594838017022746736433224600067213148764256961851845227089738954314073965564474251687445484309562512564662081858665638161 : Int) * (1221530062781221203901698903095033345280536858110446017445626736078367074520918720345375509555983073843825744770485932297101093099424299401906544657683109 : Int) = (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941 : Int) * 596919414869 * 2046390236861869076465880661817749238360193072854953645609978465272861418775704533257630434776078879591296386291851068207144146977628768626961 := rfl
  have hBridge31 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) = N3.frac (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941) (1221530062781221203901698903095033345280536858110446017445626736078367074520918720345375509555983073843825744770485932297101093099424299401906544657683109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (596919414869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47163600981 : Int) * (47163600981 : Int) * (356312787847549338287161 : Int) = (2224405257494984162361 : Int) * 596919414869 * 596919414869 := rfl
  have hBridge36 : (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) = N3.frac (2224405257494984162361) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G036082P05LogY ^ 2) = (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogY) := pow_two q11EdgeS000G036082P05LogY
  have hBridge38 : (q11EdgeS000G036082P05LogY ^ 2) = N3.frac (2224405257494984162361) (356312787847549338287161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 356312787847549338287161 - (2224405257494984162361 : Int) * 1) * (356312787847549338287161 : Int) = (354088382590054354124800 : Int) * 1 * 356312787847549338287161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2)) = N3.frac (354088382590054354124800) (356312787847549338287161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1221530062781221203901698903095033345280536858110446017445626736078367074520918720345375509555983073843825744770485932297101093099424299401906544657683109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356312787847549338287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1213904240788547485632988380974457938000313639358389091232766073335781913114881780755253164972305407260572355928487131821700844890630610000284505813811200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (354088382590054354124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941 : Int) * 356312787847549338287161 * (1213904240788547485632988380974457938000313639358389091232766073335781913114881780755253164972305407260572355928487131821700844890630610000284505813811200 : Int) = (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941 : Int) * 1221530062781221203901698903095033345280536858110446017445626736078367074520918720345375509555983073843825744770485932297101093099424299401906544657683109 * (354088382590054354124800 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))) = N3.frac (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941) (1213904240788547485632988380974457938000313639358389091232766073335781913114881780755253164972305407260572355928487131821700844890630610000284505813811200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1213904240788547485632988380974457938000313639358389091232766073335781913114881780755253164972305407260572355928487131821700844890630610000284505813811200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941 : Int) * (606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600 : Int) = (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941 : Int) * 1 * 1213904240788547485632988380974457938000313639358389091232766073335781913114881780755253164972305407260572355928487131821700844890630610000284505813811200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2)))) = N3.frac (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941) (606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G036082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G036082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G036082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G036082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288166031701 : Int) * 274877906944 - (322041507925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G036082P05LogUp - q11EdgeS000G036082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288166031700 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (322041507925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1288166031700 : Int) = (1 : Int) * 1099511627776 * (322041507925 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G036082P05LogUp - q11EdgeS000G036082P05LogDown) / q11EdgeS000G036082P05LogDown) = N3.frac (1) (1288166031700) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((29858149352603642492087386721358702608389611696342483638995101066567767243514579603077575354243909716078603015024513082162072662792 : Int) * 606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600 - (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941 : Int) * 188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795) * (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) = (1057242381139507382101512141521076460226129714004243917677628998770961002936942772047467485789635314493522475965266666013117208071631370839313474031448809 : Int) * 188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 * 606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) = N3.frac (1057242381139507382101512141521076460226129714004243917677628998770961002936942772047467485789635314493522475965266666013117208071631370839313474031448809) (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G036082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1057242381139507382101512141521076460226129714004243917677628998770961002936942772047467485789635314493522475965266666013117208071631370839313474031448809 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600) * (127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 : Int) = (108433171119449462247963461301611397377961254457046012649182525803500096737679994330805097263796994161959474708118143921218527306147170314771778882410728668040999656069 : Int) * 6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) + ((q11EdgeS000G036082P05LogK : Rat) * L2.lo)) = N3.frac (108433171119449462247963461301611397377961254457046012649182525803500096737679994330805097263796994161959474708118143921218527306147170314771778882410728668040999656069) (127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((29858149352603642492087386721358702608389611696342483638995101066567767243514579603077575354243909716078603015024513082162072662792 : Int) * 606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600 + (5713344790060722581190112677756580188723346728994008583731767129029779920721173064403198035635244749166502625275521389882864995321130635941 : Int) * 188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795) * (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) = (1057242381139633075686893477417862642705040358768395831305666866959803101813781427205723351597052184850306451349748329070873269542208793869210538905439511 : Int) * 188553865436096354107952844502667132613972714188652878826637499663663797044704445979573233241221399930711425489444007262705792598795 * 606952120394273742816494190487228969000156819679194545616383036667890956557440890377626582486152703630286177964243565910850422445315305000142252906905600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) = N3.frac (1057242381139633075686893477417862642705040358768395831305666866959803101813781427205723351597052184850306451349748329070873269542208793869210538905439511) (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288166031700 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1057242381139633075686893477417862642705040358768395831305666866959803101813781427205723351597052184850306451349748329070873269542208793869210538905439511 : Int) * 1288166031700 + (1 : Int) * 6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600) * (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) = (1057242381144816004874620956578172996117194782572242921226157230408485718867878368055938948688047805463477817697253879397213767490474444171172672499092759 : Int) * 6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 * 1288166031700 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) + ((q11EdgeS000G036082P05LogUp - q11EdgeS000G036082P05LogDown) / q11EdgeS000G036082P05LogDown)) = N3.frac (1057242381144816004874620956578172996117194782572242921226157230408485718867878368055938948688047805463477817697253879397213767490474444171172672499092759) (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G036082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1057242381144816004874620956578172996117194782572242921226157230408485718867878368055938948688047805463477817697253879397213767490474444171172672499092759 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600) * (127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 : Int) = (108433171119550716191974868932177680547937422224825525478153052625666460566963056491522456108945926442769053301168812506500465999698229132766441226666985121650496054651 : Int) * 6676473324337011170981436095359518659001725016471140001780213403346800522131849794153892407347679739933147957606679225019354646898468355001564781975961600 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) + ((q11EdgeS000G036082P05LogUp - q11EdgeS000G036082P05LogDown) / q11EdgeS000G036082P05LogDown)) + ((q11EdgeS000G036082P05LogK : Rat) * L2.hi)) = N3.frac (108433171119550716191974868932177680547937422224825525478153052625666460566963056491522456108945926442769053301168812506500465999698229132766441226666985121650496054651) (127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936234810829 : Int) * 127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 ≤ (108433171119449462247963461301611397377961254457046012649182525803500096737679994330805097263796994161959474708118143921218527306147170314771778882410728668040999656069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16070698452380896290751847092753212627043952016811667014563946187305506745925065465779457892306755715515369464973325480954491868031358047082747076027880950682347372544 rfl
  have hInt114 : (108433171119449462247963461301611397377961254457046012649182525803500096737679994330805097263796994161959474708118143921218527306147170314771778882410728668040999656069 : Int) * 1099511627776 < ((936234810829 : Int)+1) * 127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111272924219452355108887971010264950272006284045641412243023742322574569130918383061630904491491457097540583705930437813634639428097265057042557755972119049317652627455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) + ((q11EdgeS000G036082P05LogK : Rat) * L2.lo))) = N3.frac (936234810829) 1099511627776 := root129_rdn_cert (936234810829 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936234810831 : Int)-1) * 127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 < (108433171119550716191974868932177680547937422224825525478153052625666460566963056491522456108945926442769053301168812506500465999698229132766441226666985121650496054651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56964579270415888113289872384563205710231600017224325383430287493682265216564627583148729840628840203914142521051025728875313532449155646059624310296807186865586175 rfl
  have hInt118 : (108433171119550716191974868932177680547937422224825525478153052625666460566963056491522456108945926442769053301168812506500465999698229132766441226666985121650496054651 : Int) * 1099511627776 ≤ (936234810831 : Int) * 127343622671833251399639818103018162899050236062453079257587688509880075876843448527410362383798212813055953170903763294589131296128623104125304832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127286658092562835511526528230633599693340004462435854932204258222386393611626883899827213653957583972852039028382712268860255982596173948479245207689703192813134413824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) + ((q11EdgeS000G036082P05LogUp - q11EdgeS000G036082P05LogDown) / q11EdgeS000G036082P05LogDown)) + ((q11EdgeS000G036082P05LogK : Rat) * L2.hi))) = N3.frac (936234810831) 1099511627776 := root129_rup_cert (936234810831 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G036082P05LogPositive.lo = N3.frac (936234810829) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G036082P05LogPositive.hi = N3.frac (936234810831) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936234810829 : Int) * 1099511627776 = (936234810829 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) + ((q11EdgeS000G036082P05LogK : Rat) * L2.lo))) = q11EdgeS000G036082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936234810831 : Int) * 1099511627776 = (936234810831 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P05LogY * q11EdgeS000G036082P05LogP6) / ((1 : Rat) - (q11EdgeS000G036082P05LogY ^ 2))))) + ((q11EdgeS000G036082P05LogUp - q11EdgeS000G036082P05LogDown) / q11EdgeS000G036082P05LogDown)) + ((q11EdgeS000G036082P05LogK : Rat) * L2.hi))) = q11EdgeS000G036082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G036082P05LogValue : QI := ⟨((936234810829 : Rat) / 1099511627776), ((936234810831 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082P05LogValue_exact : logI q11EdgeS000G036082P05LogArgument = q11EdgeS000G036082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P05LogArgument q11EdgeS000G036082P05LogK q11EdgeS000G036082P05LogPositive q11EdgeS000G036082P05LogValue q11EdgeS000G036082P05LogK_exact q11EdgeS000G036082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P05LogArgument = N3.frac (23468365247906331848827237037918660060569) (10015688909646277542399611185102506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10015688909646277542399611185102506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10015688909646277542399611185102506249999 rfl
  have hInt7 : (0 : Int) * 10015688909646277542399611185102506250000 < (23468365247906331848827237037918660060569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23468365247906331848827237037918660060568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P05LogPositive.lo = N3.frac (936234810829) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082P05LogPositive.hi = N3.frac (936234810831) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082P05LogValue.lo = N3.frac (936234810829) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082P05LogValue.hi = N3.frac (936234810831) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936234810829 : Int) * 1099511627776 = (936234810829 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082P05LogPositive.lo = q11EdgeS000G036082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936234810831 : Int) * 1099511627776 = (936234810831 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082P05LogPositive.hi = q11EdgeS000G036082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P05AtanMagnitude : Rat := ((153059610167516265413 : Rat) / 6412564485000000000)
def q11EdgeS000G036082P05AtanReduced : Rat := ((6412564485000000000 : Rat) / 153059610167516265413)
def q11EdgeS000G036082P05AtanRatio : Rat := ((6412564485000000000 : Rat) / 153059610167516265413)
def q11EdgeS000G036082P05AtanDown : Rat := ((46064988715 : Rat) / 1099511627776)
def q11EdgeS000G036082P05AtanUp : Rat := ((11516247179 : Rat) / 274877906944)
def q11EdgeS000G036082P05AtanIndex : Nat := 0
theorem q11EdgeS000G036082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P05AtanArgument = q11EdgeS000G036082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P05AtanArgument = N3.frac (153059610167516265413) (6412564485000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6412564485000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6412564484999999999 rfl
  have hInt5 : (0 : Int) * 6412564485000000000 ≤ (153059610167516265413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153059610167516265413 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P05AtanMagnitude = N3.frac (153059610167516265413) (6412564485000000000) := rfl
  have hInt8 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (153059610167516265413 : Int) * 6412564485000000000 = (153059610167516265413 : Int) * 6412564485000000000 := rfl
  have hBridge11 : q11EdgeS000G036082P05AtanArgument = q11EdgeS000G036082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P05AtanMagnitude = q11EdgeS000G036082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P05AtanMagnitude = N3.frac (153059610167516265413) (6412564485000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6412564485000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6412564484999999999 rfl
  have hInt5 : (1 : Int) * 6412564485000000000 < (153059610167516265413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146647045682516265412 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6412564485000000000 * (153059610167516265413 : Int) = (6412564485000000000 : Int) * 1 * (153059610167516265413 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P05AtanMagnitude) = N3.frac (6412564485000000000) (153059610167516265413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P05AtanReduced = N3.frac (6412564485000000000) (153059610167516265413) := rfl
  have hInt14 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6412564485000000000 : Int) * 153059610167516265413 = (6412564485000000000 : Int) * 153059610167516265413 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P05AtanMagnitude) = q11EdgeS000G036082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P05AtanIndex_exact : atIdx q11EdgeS000G036082P05AtanReduced = q11EdgeS000G036082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P05AtanReduced = N3.frac (6412564485000000000) (153059610167516265413) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (153059610167516265413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153059610167516265412 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6412564485000000000 : Int) * 8 < (1 : Int) * 153059610167516265413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101759094287516265412 rfl
  have hBridge13 : q11EdgeS000G036082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P05AtanIndex]
theorem q11EdgeS000G036082P05AtanRatio_exact : (q11EdgeS000G036082P05AtanReduced - (q11EdgeS000G036082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P05AtanReduced * ((q11EdgeS000G036082P05AtanIndex : Rat) / 4)) = q11EdgeS000G036082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P05AtanReduced = N3.frac (6412564485000000000) (153059610167516265413) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6412564485000000000 : Int) * 1 - (0 : Int) * 153059610167516265413) * (153059610167516265413 : Int) = (6412564485000000000 : Int) * 153059610167516265413 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P05AtanReduced - ((q11EdgeS000G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (6412564485000000000) (153059610167516265413) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6412564485000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 153059610167516265413 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P05AtanReduced * ((q11EdgeS000G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P05AtanReduced * ((q11EdgeS000G036082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6412564485000000000 : Int) * 1 * (153059610167516265413 : Int) = (6412564485000000000 : Int) * 153059610167516265413 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P05AtanReduced - ((q11EdgeS000G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P05AtanReduced * ((q11EdgeS000G036082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6412564485000000000) (153059610167516265413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P05AtanRatio = N3.frac (6412564485000000000) (153059610167516265413) := rfl
  have hInt35 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (153059610167516265413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6412564485000000000 : Int) * 153059610167516265413 = (6412564485000000000 : Int) * 153059610167516265413 := rfl
  have hBridge38 : ((q11EdgeS000G036082P05AtanReduced - ((q11EdgeS000G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P05AtanReduced * ((q11EdgeS000G036082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P05AtanDown_exact : rdn q11EdgeS000G036082P05AtanRatio = q11EdgeS000G036082P05AtanDown := by
  have hBridge1 : q11EdgeS000G036082P05AtanRatio = N3.frac (6412564485000000000) (153059610167516265413) := rfl
  have hInt2 : 0 < (153059610167516265413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46064988715 : Int) * 153059610167516265413 ≤ (6412564485000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31981109531210185705 rfl
  have hInt4 : (6412564485000000000 : Int) * 1099511627776 < ((46064988715 : Int)+1) * 153059610167516265413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121078500636306079707 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P05AtanRatio) = N3.frac (46064988715) 1099511627776 := root129_rdn_cert (46064988715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46064988715 : Int) * 1099511627776 = (46064988715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P05AtanRatio) = q11EdgeS000G036082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P05AtanUp_exact : rup q11EdgeS000G036082P05AtanRatio = q11EdgeS000G036082P05AtanUp := by
  have hBridge1 : q11EdgeS000G036082P05AtanRatio = N3.frac (6412564485000000000) (153059610167516265413) := rfl
  have hInt2 : 0 < (153059610167516265413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46064988716 : Int)-1) * 153059610167516265413 < (6412564485000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31981109531210185704 rfl
  have hInt4 : (6412564485000000000 : Int) * 1099511627776 ≤ (46064988716 : Int) * 153059610167516265413 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121078500636306079708 rfl
  have hBridge5 : (rup q11EdgeS000G036082P05AtanRatio) = N3.frac (46064988716) 1099511627776 := root129_rup_cert (46064988716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P05AtanUp = N3.frac (11516247179) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46064988716 : Int) * 274877906944 = (11516247179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P05AtanRatio) = q11EdgeS000G036082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P05AtanH0 : Rat := ((1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G036082P05AtanH1 : Rat := ((492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G036082P05AtanH2 : Rat := ((1222891974114352954236187673810623086942423804111618615741805052346322610893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G036082P05AtanH3 : Rat := ((144491416112819123576678174227368608593914781542799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G036082P05AtanH4 : Rat := ((13279086167093103225606911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G036082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P05AtanP1 : Rat := ((2121983185313077351225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G036082P05AtanP2 : Rat := ((4502812638751433974905595731100062009000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G036082P05AtanP3 : Rat := ((9554892706045750943390137843836030166480119673701792784369515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G036082P05AtanP4 : Rat := ((20275321659699651842219635648474841188359381602123682641850011558308991158511250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G036082P05AtanP5 : Rat := ((43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G036082P05AtanP6 : Rat := ((91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G036082P05AtanH6_exact : hsum (-q11EdgeS000G036082P05AtanDown ^ 2) 6 0 = q11EdgeS000G036082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge8 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (-2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P05AtanH5_exact : hsum (-q11EdgeS000G036082P05AtanDown ^ 2) 5 1 = q11EdgeS000G036082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge8 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (-2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2121983185313077351225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH6)) = q11EdgeS000G036082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P05AtanDown ^ 2) 5 0 q11EdgeS000G036082P05AtanH6 q11EdgeS000G036082P05AtanH5 q11EdgeS000G036082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1f28b84f356a0eb6 : q11EdgeS000G036082P05AtanH4 = N3.frac (13279086167093103225606911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanH4_exact : hsum (-q11EdgeS000G036082P05AtanDown ^ 2) 4 2 = q11EdgeS000G036082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge8 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (-2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P05AtanH4 = N3.frac (13279086167093103225606911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f28b84f356a0eb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2121983185313077351225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2121983185313077351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH5) = N3.frac (-2121983185313077351225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2121983185313077351225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279086167093103225606911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH5)) = N3.frac (13279086167093103225606911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279086167093103225606911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279086167093103225606911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH5)) = q11EdgeS000G036082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P05AtanDown ^ 2) 4 1 q11EdgeS000G036082P05AtanH5 q11EdgeS000G036082P05AtanH4 q11EdgeS000G036082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_97cdc56f584249f8 : q11EdgeS000G036082P05AtanH3 = N3.frac (144491416112819123576678174227368608593914781542799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanH3_exact : hsum (-q11EdgeS000G036082P05AtanDown ^ 2) 3 3 = q11EdgeS000G036082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge8 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (-2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P05AtanH3 = N3.frac (144491416112819123576678174227368608593914781542799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97cdc56f584249f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P05AtanH4 = N3.frac (13279086167093103225606911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f28b84f356a0eb6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2121983185313077351225 : Int) * (13279086167093103225606911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28177997562895046498089173077630050288934315975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH4) = N3.frac (-28177997562895046498089173077630050288934315975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28177997562895046498089173077630050288934315975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144491416112819123576678174227368608593914781542799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH4)) = N3.frac (144491416112819123576678174227368608593914781542799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144491416112819123576678174227368608593914781542799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144491416112819123576678174227368608593914781542799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH4)) = q11EdgeS000G036082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P05AtanDown ^ 2) 3 2 q11EdgeS000G036082P05AtanH4 q11EdgeS000G036082P05AtanH3 q11EdgeS000G036082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d81517e0ae7aab9c : q11EdgeS000G036082P05AtanH2 = N3.frac (1222891974114352954236187673810623086942423804111618615741805052346322610893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanH2_exact : hsum (-q11EdgeS000G036082P05AtanDown ^ 2) 2 4 = q11EdgeS000G036082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge8 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (-2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P05AtanH2 = N3.frac (1222891974114352954236187673810623086942423804111618615741805052346322610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d81517e0ae7aab9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P05AtanH3 = N3.frac (144491416112819123576678174227368608593914781542799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97cdc56f584249f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2121983185313077351225 : Int) * (144491416112819123576678174227368608593914781542799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-306608355413477233007498840843888905204507284637064447293609029892578775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH3) = N3.frac (-306608355413477233007498840843888905204507284637064447293609029892578775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-306608355413477233007498840843888905204507284637064447293609029892578775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222891974114352954236187673810623086942423804111618615741805052346322610893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH3)) = N3.frac (1222891974114352954236187673810623086942423804111618615741805052346322610893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222891974114352954236187673810623086942423804111618615741805052346322610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222891974114352954236187673810623086942423804111618615741805052346322610893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH3)) = q11EdgeS000G036082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P05AtanDown ^ 2) 2 3 q11EdgeS000G036082P05AtanH3 q11EdgeS000G036082P05AtanH2 q11EdgeS000G036082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea7c609ceed99d19 : q11EdgeS000G036082P05AtanH1 = N3.frac (492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanH1_exact : hsum (-q11EdgeS000G036082P05AtanDown ^ 2) 1 5 = q11EdgeS000G036082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge8 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (-2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P05AtanH1 = N3.frac (492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea7c609ceed99d19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P05AtanH2 = N3.frac (1222891974114352954236187673810623086942423804111618615741805052346322610893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d81517e0ae7aab9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2121983185313077351225 : Int) * (1222891974114352954236187673810623086942423804111618615741805052346322610893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-518991241304994403226859530099485268964648110759071098881948088618157358237830597718541354378785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH2) = N3.frac (-518991241304994403226859530099485268964648110759071098881948088618157358237830597718541354378785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-518991241304994403226859530099485268964648110759071098881948088618157358237830597718541354378785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH2)) = N3.frac (492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH2)) = q11EdgeS000G036082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P05AtanDown ^ 2) 1 4 q11EdgeS000G036082P05AtanH2 q11EdgeS000G036082P05AtanH1 q11EdgeS000G036082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e2f31513a6de0a49 : q11EdgeS000G036082P05AtanH0 = N3.frac (1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanH0_exact : hsum (-q11EdgeS000G036082P05AtanDown ^ 2) 0 6 = q11EdgeS000G036082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge8 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (-2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P05AtanH0 = N3.frac (1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2f31513a6de0a49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P05AtanH1 = N3.frac (492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea7c609ceed99d19
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2121983185313077351225 : Int) * (492894014056425234630023154595067053204260096553627718758884663318314599297090136457585700727970271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1045912809969201941450032360361604562947982575721730369871234842269620737075411942771532549413409909984241621715225431975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH1) = N3.frac (-1045912809969201941450032360361604562947982575721730369871234842269620737075411942771532549413409909984241621715225431975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1045912809969201941450032360361604562947982575721730369871234842269620737075411942771532549413409909984241621715225431975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH1)) = N3.frac (1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P05AtanDown ^ 2)) * q11EdgeS000G036082P05AtanH1)) = q11EdgeS000G036082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P05AtanDown ^ 2) 0 5 q11EdgeS000G036082P05AtanH1 q11EdgeS000G036082P05AtanH0 q11EdgeS000G036082P05AtanH1_exact hBridge33
theorem q11EdgeS000G036082P05AtanP0_exact : (q11EdgeS000G036082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8885bd127d5b2835 : q11EdgeS000G036082P05AtanP1 = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanP1_exact : (q11EdgeS000G036082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P05AtanP1 = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8885bd127d5b2835
  have hBridge2 : q11EdgeS000G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge10 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2121983185313077351225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P05AtanP0 * (q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2121983185313077351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2121983185313077351225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P05AtanP0 * (q11EdgeS000G036082P05AtanDown ^ 2)) = q11EdgeS000G036082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05AtanDown ^ 2) 0 q11EdgeS000G036082P05AtanP0 q11EdgeS000G036082P05AtanP1 q11EdgeS000G036082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_20927726e921231d : q11EdgeS000G036082P05AtanP2 = N3.frac (4502812638751433974905595731100062009000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanP2_exact : (q11EdgeS000G036082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P05AtanP2 = N3.frac (4502812638751433974905595731100062009000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20927726e921231d
  have hBridge2 : q11EdgeS000G036082P05AtanP1 = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8885bd127d5b2835
  have hBridge3 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge10 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2121983185313077351225 : Int) * (2121983185313077351225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4502812638751433974905595731100062009000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P05AtanP1 * (q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (4502812638751433974905595731100062009000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4502812638751433974905595731100062009000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4502812638751433974905595731100062009000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P05AtanP1 * (q11EdgeS000G036082P05AtanDown ^ 2)) = q11EdgeS000G036082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05AtanDown ^ 2) 1 q11EdgeS000G036082P05AtanP1 q11EdgeS000G036082P05AtanP2 q11EdgeS000G036082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d14707506796e94 : q11EdgeS000G036082P05AtanP3 = N3.frac (9554892706045750943390137843836030166480119673701792784369515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanP3_exact : (q11EdgeS000G036082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P05AtanP3 = N3.frac (9554892706045750943390137843836030166480119673701792784369515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d14707506796e94
  have hBridge2 : q11EdgeS000G036082P05AtanP2 = N3.frac (4502812638751433974905595731100062009000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20927726e921231d
  have hBridge3 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge10 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4502812638751433974905595731100062009000625 : Int) * (2121983185313077351225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9554892706045750943390137843836030166480119673701792784369515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P05AtanP2 * (q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (9554892706045750943390137843836030166480119673701792784369515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9554892706045750943390137843836030166480119673701792784369515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9554892706045750943390137843836030166480119673701792784369515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P05AtanP2 * (q11EdgeS000G036082P05AtanDown ^ 2)) = q11EdgeS000G036082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05AtanDown ^ 2) 2 q11EdgeS000G036082P05AtanP2 q11EdgeS000G036082P05AtanP3 q11EdgeS000G036082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07814174deaee167 : q11EdgeS000G036082P05AtanP4 = N3.frac (20275321659699651842219635648474841188359381602123682641850011558308991158511250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanP4_exact : (q11EdgeS000G036082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P05AtanP4 = N3.frac (20275321659699651842219635648474841188359381602123682641850011558308991158511250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07814174deaee167
  have hBridge2 : q11EdgeS000G036082P05AtanP3 = N3.frac (9554892706045750943390137843836030166480119673701792784369515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d14707506796e94
  have hBridge3 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge10 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9554892706045750943390137843836030166480119673701792784369515625 : Int) * (2121983185313077351225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20275321659699651842219635648474841188359381602123682641850011558308991158511250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P05AtanP3 * (q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (20275321659699651842219635648474841188359381602123682641850011558308991158511250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20275321659699651842219635648474841188359381602123682641850011558308991158511250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20275321659699651842219635648474841188359381602123682641850011558308991158511250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P05AtanP3 * (q11EdgeS000G036082P05AtanDown ^ 2)) = q11EdgeS000G036082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05AtanDown ^ 2) 3 q11EdgeS000G036082P05AtanP3 q11EdgeS000G036082P05AtanP4 q11EdgeS000G036082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f13199d7ed9320f6 : q11EdgeS000G036082P05AtanP5 = N3.frac (43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanP5_exact : (q11EdgeS000G036082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P05AtanP5 = N3.frac (43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f13199d7ed9320f6
  have hBridge2 : q11EdgeS000G036082P05AtanP4 = N3.frac (20275321659699651842219635648474841188359381602123682641850011558308991158511250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07814174deaee167
  have hBridge3 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge10 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20275321659699651842219635648474841188359381602123682641850011558308991158511250390625 : Int) * (2121983185313077351225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P05AtanP4 * (q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P05AtanP4 * (q11EdgeS000G036082P05AtanDown ^ 2)) = q11EdgeS000G036082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05AtanDown ^ 2) 4 q11EdgeS000G036082P05AtanP4 q11EdgeS000G036082P05AtanP5 q11EdgeS000G036082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ca09400734435cca : q11EdgeS000G036082P05AtanP6 = N3.frac (91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanP6_exact : (q11EdgeS000G036082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P05AtanP6 = N3.frac (91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ca09400734435cca
  have hBridge2 : q11EdgeS000G036082P05AtanP5 = N3.frac (43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f13199d7ed9320f6
  have hBridge3 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46064988715 : Int) * (46064988715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2121983185313077351225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P05AtanDown ^ 2) = (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanDown) := pow_two q11EdgeS000G036082P05AtanDown
  have hBridge10 : (q11EdgeS000G036082P05AtanDown ^ 2) = N3.frac (2121983185313077351225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43023891638696697359997977750706999050753113987008901351653981215140238225085556554239578027284621572265625 : Int) * (2121983185313077351225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P05AtanP5 * (q11EdgeS000G036082P05AtanDown ^ 2)) = N3.frac (91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P05AtanP5 * (q11EdgeS000G036082P05AtanDown ^ 2)) = q11EdgeS000G036082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P05AtanDown ^ 2) 5 q11EdgeS000G036082P05AtanP5 q11EdgeS000G036082P05AtanP6 q11EdgeS000G036082P05AtanP5_exact hBridge19
def q11EdgeS000G036082P05AtanSeries : QI := ⟨((1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Rat) / (9009 * 2 ^ 520)), ((1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G036082P05AtanShifted : QI := ⟨((1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Rat) / (9009 * 2 ^ 520)), ((1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G036082P05AtanPositive : QI := ⟨((4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G036082P05AtanValue : QI := ⟨((1681070761175 : Rat) / 1099511627776), ((1681070761177 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_efdae688a5722b34 : q11EdgeS000G036082P05AtanSeries.lo = N3.frac (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59ebcbd866c5aef9 : q11EdgeS000G036082P05AtanSeries.hi = N3.frac (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanSeries_exact : atser q11EdgeS000G036082P05AtanRatio = q11EdgeS000G036082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P05AtanRatio q11EdgeS000G036082P05AtanDown q11EdgeS000G036082P05AtanUp q11EdgeS000G036082P05AtanH0 q11EdgeS000G036082P05AtanP6 q11EdgeS000G036082P05AtanSeries
    q11EdgeS000G036082P05AtanDown_exact q11EdgeS000G036082P05AtanUp_exact q11EdgeS000G036082P05AtanH0_exact q11EdgeS000G036082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P05AtanDown = N3.frac (46064988715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082P05AtanUp = N3.frac (11516247179) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G036082P05AtanH0 = N3.frac (1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2f31513a6de0a49
  have hBridge7 : q11EdgeS000G036082P05AtanP6 = N3.frac (91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ca09400734435cca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46064988715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46064988715 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (46064988715 : Int) * (1788453252704258450690101953837725624347538131854930164021775699240399181320595535935572697273722107275096656555398787477593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (82385078903126708763482930465734281826835673281929540022776196599770222359628472159951533266976120137673346884758675917480004860362995 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanH0) = N3.frac (82385078903126708763482930465734281826835673281929540022776196599770222359628472159951533266976120137673346884758675917480004860362995) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46064988715 : Int) * (91295974624046293146584187141627990993056900100699571382006765972506603642087808844888206430399703318279898704537041797119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4205548040781618861434982421476541511823287746491608119317478628577162697035752813478852414652952766295911587035841949683776532401123046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanP6) = N3.frac (4205548040781618861434982421476541511823287746491608119317478628577162697035752813478852414652952766295911587035841949683776532401123046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4205548040781618861434982421476541511823287746491608119317478628577162697035752813478852414652952766295911587035841949683776532401123046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4205548040781618861434982421476541511823287746491608119317478628577162697035752813478852414652952766295911587035841949683776532401123046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanP6) / (13 : Rat)) = N3.frac (4205548040781618861434982421476541511823287746491608119317478628577162697035752813478852414652952766295911587035841949683776532401123046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((82385078903126708763482930465734281826835673281929540022776196599770222359628472159951533266976120137673346884758675917480004860362995 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4205548040781618861434982421476541511823287746491608119317478628577162697035752813478852414652952766295911587035841949683776532401123046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanH0) - ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanP6) / (13 : Rat))) = N3.frac (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((82385078903126708763482930465734281826835673281929540022776196599770222359628472159951533266976120137673346884758675917480004860362995 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4205548040781618861434982421476541511823287746491608119317478628577162697035752813478852414652952766295911587035841949683776532401123046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1294766837480718567305445305890886417034131785607954110016400805420957180155381200739462631024497807185506436642839851949874967127451571466602189254720040126935 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanH0) + ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanP6) / (13 : Rat))) = N3.frac (1294766837480718567305445305890886417034131785607954110016400805420957180155381200739462631024497807185506436642839851949874967127451571466602189254720040126935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11516247179 : Int) * 1099511627776 - (46064988715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G036082P05AtanUp - q11EdgeS000G036082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1294766837480718567305445305890886417034131785607954110016400805420957180155381200739462631024497807185506436642839851949874967127451571466602189254720040126935 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanH0) + ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P05AtanUp - q11EdgeS000G036082P05AtanDown)) = N3.frac (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P05AtanSeries.lo = N3.frac (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efdae688a5722b34
  have hBridge52 : q11EdgeS000G036082P05AtanSeries.hi = N3.frac (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59ebcbd866c5aef9
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanH0) - ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanP6) / (13 : Rat))) = q11EdgeS000G036082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanH0) + ((q11EdgeS000G036082P05AtanDown * q11EdgeS000G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P05AtanUp - q11EdgeS000G036082P05AtanDown)) = q11EdgeS000G036082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11c560735184539d : q11EdgeS000G036082P05AtanShifted.lo = N3.frac (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2b33956afb37a5c : q11EdgeS000G036082P05AtanShifted.hi = N3.frac (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanShifted_exact : atanS q11EdgeS000G036082P05AtanReduced = q11EdgeS000G036082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P05AtanReduced q11EdgeS000G036082P05AtanRatio q11EdgeS000G036082P05AtanIndex q11EdgeS000G036082P05AtanSeries q11EdgeS000G036082P05AtanShifted
    q11EdgeS000G036082P05AtanIndex_exact q11EdgeS000G036082P05AtanRatio_exact q11EdgeS000G036082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P05AtanSeries.lo = N3.frac (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efdae688a5722b34
  have hBridge5 : q11EdgeS000G036082P05AtanSeries.hi = N3.frac (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59ebcbd866c5aef9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P05AtanSeries.lo) = N3.frac (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P05AtanSeries.hi) = N3.frac (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P05AtanShifted.lo = N3.frac (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11c560735184539d
  have hBridge17 : q11EdgeS000G036082P05AtanShifted.hi = N3.frac (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2b33956afb37a5c
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P05AtanSeries.lo) = q11EdgeS000G036082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P05AtanSeries.hi) = q11EdgeS000G036082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5fd0da93a25034e5 : q11EdgeS000G036082P05AtanPositive.lo = N3.frac (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82a83cb87a5f7ae0 : q11EdgeS000G036082P05AtanPositive.hi = N3.frac (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P05AtanPositive_exact : atanP q11EdgeS000G036082P05AtanMagnitude = q11EdgeS000G036082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P05AtanMagnitude q11EdgeS000G036082P05AtanReduced q11EdgeS000G036082P05AtanShifted q11EdgeS000G036082P05AtanPositive
    q11EdgeS000G036082P05AtanReduced_exact q11EdgeS000G036082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P05AtanMagnitude = N3.frac (153059610167516265413) (6412564485000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6412564485000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6412564484999999999 rfl
  have hInt7 : (1 : Int) * 6412564485000000000 < (153059610167516265413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146647045682516265412 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P05AtanShifted.lo = N3.frac (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11c560735184539d
  have hBridge24 : q11EdgeS000G036082P05AtanShifted.hi = N3.frac (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2b33956afb37a5c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1294766837508842399995242079903403226477338420856443230683669530519047325204646174734489899496161644868005435811018732772347719393116662279496897417044408322519 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P05AtanShifted.hi) = N3.frac (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1294766837480718561476555721367562675085246149441467574629323988783588326781355821531515132932944407703816989933847317863741507495774629204887915346763497158185 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P05AtanShifted.lo) = N3.frac (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P05AtanPositive.lo = N3.frac (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fd0da93a25034e5
  have hBridge46 : q11EdgeS000G036082P05AtanPositive.hi = N3.frac (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82a83cb87a5f7ae0
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P05AtanShifted.hi) = q11EdgeS000G036082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P05AtanShifted.lo) = q11EdgeS000G036082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P05AtanValue_exact : atanI q11EdgeS000G036082P05AtanArgument = q11EdgeS000G036082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P05AtanArgument q11EdgeS000G036082P05AtanMagnitude q11EdgeS000G036082P05AtanPositive q11EdgeS000G036082P05AtanValue
    q11EdgeS000G036082P05AtanMagnitude_exact q11EdgeS000G036082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P05AtanArgument = N3.frac (153059610167516265413) (6412564485000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6412564485000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6412564484999999999 rfl
  have hInt7 : (0 : Int) * 6412564485000000000 ≤ (153059610167516265413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153059610167516265413 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P05AtanPositive.lo = N3.frac (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fd0da93a25034e5
  have hBridge10 : q11EdgeS000G036082P05AtanPositive.hi = N3.frac (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82a83cb87a5f7ae0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681070761175 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2153262603078173541056289521631925624075956269936255926854733197846867177210825858803250626645859540942316679980202832249211112609860015263131932209047025600112748749737951232 rfl
  have hInt13 : (4508796007825426641244070913692643440081513925909664575008755583899219997875986982864089325040297748000810798948672378528237657572430746180315169543786228086269253386126468057 : Int) * 1099511627776 < ((1681070761175 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 795734995575460669638593076240058452156016549343941141990763995670939759970145447691087399530547514234917133750316035722992713812328135338611738296221812799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P05AtanPositive.lo) = N3.frac (1681070761175) 1099511627776 := root129_rdn_cert (1681070761175 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681070761177 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2153263230493831789185023610507452673264139029563042470602088256440953561510119340395894057618753884619153314995805682482695151177783970551655190568358110905878453218101428223 rfl
  have hInt17 : (4508796007828108739506218699245253094383898505774384570010576758357050102179955141248649067291817041366109908921051016330655638536200340439553418563886299924133432859258280999 : Int) * 1099511627776 ≤ (1681070761177 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 795734368159802421509858987364531402967833789717154598243408937076853375670851966098443968557653170558080498734713185489508675244404180050088479936910727494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G036082P05AtanPositive.hi) = N3.frac (1681070761177) 1099511627776 := root129_rup_cert (1681070761177 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P05AtanValue.lo = N3.frac (1681070761175) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082P05AtanValue.hi = N3.frac (1681070761177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681070761175 : Int) * 1099511627776 = (1681070761175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P05AtanPositive.lo) = q11EdgeS000G036082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681070761177 : Int) * 1099511627776 = (1681070761177 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P05AtanPositive.hi) = q11EdgeS000G036082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P05 : EV := ⟨⟨((-107242130961 : Rat) / 137438953472), ((-428968523843 : Rat) / 549755813888)⟩, ⟨((936234810829 : Rat) / 2199023255552), ((936234810831 : Rat) / 2199023255552)⟩, ⟨((1681070761175 : Rat) / 1099511627776), ((1681070761177 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082P05AtU_exact : edge q11EdgeS000G036082P05U q11EdgeS000G036082Y = q11EdgeS000G036082P05 := by
  refine q11Edge082_exact q11EdgeS000G036082P05U q11EdgeS000G036082Y q11EdgeS000G036082P05LogArgument q11EdgeS000G036082P05AtanArgument q11EdgeS000G036082P05LogValue q11EdgeS000G036082P05AtanValue q11EdgeS000G036082P05
    q11EdgeS000G036082P05LogArgument_exact q11EdgeS000G036082P05AtanArgument_exact q11EdgeS000G036082P05LogValue_exact q11EdgeS000G036082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P05U = N3.frac (153059610167516265413) (100078413804607622500) := rfl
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
  have hInt17 : 0 < (100078413804607622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100078413804607622499 rfl
  have hInt18 : (0 : Int) * 100078413804607622500 ≤ (153059610167516265413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153059610167516265413 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P05LogValue.lo = N3.frac (936234810829) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082P05LogValue.hi = N3.frac (936234810831) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936234810829 : Int) * (2199023255552 : Int) = (936234810829 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.lo) = N3.frac (936234810829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936234810831 : Int) * (2199023255552 : Int) = (936234810831 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.hi) = N3.frac (936234810831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P05AtanValue.lo = N3.frac (1681070761175) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082P05AtanValue.hi = N3.frac (1681070761177) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936234810829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262788444723 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262788444723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (153059610167516265413 : Int) * (-1262788444723 : Int) * (220074759335088472447904645120000 : Int) = (-193281907073346542296687547265599 : Int) * 100078413804607622500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.lo) - (1 : Rat))) = N3.frac (-193281907073346542296687547265599) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1681070761175 : Int) * (343866811461075738199851008 : Int) = (33687420812133505843359375 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P05AtanValue.lo) = N3.frac (33687420812133505843359375) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-193281907073346542296687547265599 : Int) * 343866811461075738199851008 + (33687420812133505843359375 : Int) * 220074759335088472447904645120000) * (220074759335088472447904645120000 : Int) = (-171721957753581098556937547265599 : Int) * 220074759335088472447904645120000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P05AtanValue.lo)) = N3.frac (-171721957753581098556937547265599) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936234810831 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262788444721 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262788444721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (153059610167516265413 : Int) * (-1262788444721 : Int) * (220074759335088472447904645120000 : Int) = (-193281907073040423076352514734773 : Int) * 100078413804607622500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.hi) - (1 : Rat))) = N3.frac (-193281907073040423076352514734773) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1681070761177 : Int) * (343866811461075738199851008 : Int) = (33687420812173584371390625 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P05AtanValue.hi) = N3.frac (33687420812173584371390625) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-193281907073040423076352514734773 : Int) * 343866811461075738199851008 + (33687420812173584371390625 : Int) * 220074759335088472447904645120000) * (220074759335088472447904645120000 : Int) = (-171721957753249329078662514734773 : Int) * 220074759335088472447904645120000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P05AtanValue.hi)) = N3.frac (-171721957753249329078662514734773) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220074759335088472447904645120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-857937047688 : Int) * 220074759335088472447904645120000 ≤ (-171721957753581098556937547265599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71463990672354404422462184882176 rfl
  have hInt80 : (-171721957753581098556937547265599 : Int) * 1099511627776 < ((-857937047688 : Int)+1) * 220074759335088472447904645120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148610768662734068025442460237823 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P05AtanValue.lo))) = N3.frac (-857937047688) 1099511627776 := root129_rdn_cert (-857937047688 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220074759335088472447904645120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-857937047686 : Int)-1) * 220074759335088472447904645120000 < (-171721957753249329078662514734773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216173630441841218562405697585151 rfl
  have hInt84 : (-171721957753249329078662514734773 : Int) * 1099511627776 ≤ (-857937047686 : Int) * 220074759335088472447904645120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3901128893247253885498947534848 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P05AtanValue.hi))) = N3.frac (-857937047686) 1099511627776 := root129_rup_cert (-857937047686 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P05.g.lo = N3.frac (-107242130961) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-857937047688 : Int) * 137438953472 = (-107242130961 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P05AtanValue.lo))) = q11EdgeS000G036082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P05.g.hi = N3.frac (-428968523843) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-857937047686 : Int) * 549755813888 = (-428968523843 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P05AtanValue.hi))) = q11EdgeS000G036082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P05.l.lo = N3.frac (936234810829) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936234810829 : Int) * 2199023255552 = (936234810829 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.lo) = q11EdgeS000G036082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P05.l.hi = N3.frac (936234810831) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936234810831 : Int) * 2199023255552 = (936234810831 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P05LogValue.hi) = q11EdgeS000G036082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P05.a.lo = N3.frac (1681070761175) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681070761175 : Int) * 1099511627776 = (1681070761175 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082P05AtanValue.lo = q11EdgeS000G036082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P05.a.hi = N3.frac (1681070761177) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681070761177 : Int) * 1099511627776 = (1681070761177 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082P05AtanValue.hi = q11EdgeS000G036082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P05_exact : edge (q11EdgeS000G036082X - pinnedEdge 5) q11EdgeS000G036082Y = q11EdgeS000G036082P05 := by
  rw [q11EdgeS000G036082P05U_exact]
  exact q11EdgeS000G036082P05AtU_exact

end Li2Lean.P0.Q11Data
end
