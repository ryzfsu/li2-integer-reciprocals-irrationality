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
def q11EdgeS000G036082P01U : Rat := ((203098817069820076663 : Rat) / 100078413804607622500)
def q11EdgeS000G036082P01LogArgument : Rat := ((41290250478434522266309058447227197215569 : Rat) / 10015688909646277542399611185102506250000)
def q11EdgeS000G036082P01AtanArgument : Rat := ((203098817069820076663 : Rat) / 6412564485000000000)
theorem q11EdgeS000G036082P01U_exact : q11EdgeS000G036082X - pinnedEdge 1 = q11EdgeS000G036082P01U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (12 : Int) * 200156827609215245000) * (100078413804607622500 : Int) = (203098817069820076663 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 1) = N3.frac (203098817069820076663) (100078413804607622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P01U = N3.frac (203098817069820076663) (100078413804607622500) := rfl
  have hInt9 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203098817069820076663 : Int) * 100078413804607622500 = (203098817069820076663 : Int) * 100078413804607622500 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 1) = q11EdgeS000G036082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P01LogArgument_exact : q11EdgeS000G036082P01U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P01LogArgument := by
  have hBridge1 : q11EdgeS000G036082P01U = N3.frac (203098817069820076663) (100078413804607622500) := rfl
  have hInt2 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203098817069820076663 : Int) * (203098817069820076663 : Int) * (10015688909646277542399611185102506250000 : Int) = (41249129495160238951084058447227197215569 : Int) * 100078413804607622500 * 100078413804607622500 := rfl
  have hBridge6 : (q11EdgeS000G036082P01U * q11EdgeS000G036082P01U) = N3.frac (41249129495160238951084058447227197215569) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01U ^ 2) = (q11EdgeS000G036082P01U * q11EdgeS000G036082P01U) := pow_two q11EdgeS000G036082P01U
  have hBridge8 : (q11EdgeS000G036082P01U ^ 2) = N3.frac (41249129495160238951084058447227197215569) (10015688909646277542399611185102506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((41249129495160238951084058447227197215569 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 10015688909646277542399611185102506250000) * (10015688909646277542399611185102506250000 : Int) = (41290250478434522266309058447227197215569 : Int) * 10015688909646277542399611185102506250000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P01U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (41290250478434522266309058447227197215569) (10015688909646277542399611185102506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P01LogArgument = N3.frac (41290250478434522266309058447227197215569) (10015688909646277542399611185102506250000) := rfl
  have hInt23 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41290250478434522266309058447227197215569 : Int) * 10015688909646277542399611185102506250000 = (41290250478434522266309058447227197215569 : Int) * 10015688909646277542399611185102506250000 := rfl
  have hBridge26 : ((q11EdgeS000G036082P01U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P01AtanArgument_exact : q11EdgeS000G036082P01U / q11EdgeS000G036082Y = q11EdgeS000G036082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P01U = N3.frac (203098817069820076663) (100078413804607622500) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (203098817069820076663 : Int) * 40031365521843049 * (6412564485000000000 : Int) = (203098817069820076663 : Int) * 100078413804607622500 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P01U / q11EdgeS000G036082Y) = N3.frac (203098817069820076663) (6412564485000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P01AtanArgument = N3.frac (203098817069820076663) (6412564485000000000) := rfl
  have hInt10 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203098817069820076663 : Int) * 6412564485000000000 = (203098817069820076663 : Int) * 6412564485000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P01U / q11EdgeS000G036082Y) = q11EdgeS000G036082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P01LogK : Int := 2
def q11EdgeS000G036082P01LogDown : Rat := ((70824993487 : Rat) / 68719476736)
def q11EdgeS000G036082P01LogUp : Rat := ((1133199895793 : Rat) / 1099511627776)
def q11EdgeS000G036082P01LogY : Rat := ((2105516751 : Rat) / 139544470223)
theorem q11EdgeS000G036082P01LogK_exact : logRed q11EdgeS000G036082P01LogArgument = q11EdgeS000G036082P01LogK := by
  have hBridge1 : q11EdgeS000G036082P01LogArgument = N3.frac (41290250478434522266309058447227197215569) (10015688909646277542399611185102506250000) := rfl
  have hInt2 : (10015688909646277542399611185102506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2434339573349776007918365121539755543471 : Int) * 41290250478434522266309058447227197215569 + (10035704147756675237571539655365563604566 : Int) * 10015688909646277542399611185102506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P01LogArgument.num = (41290250478434522266309058447227197215569 : Int) ∧ q11EdgeS000G036082P01LogArgument.den = (10015688909646277542399611185102506250000 : Nat) := N3.canonical hInt2 (-2434339573349776007918365121539755543471) (10035704147756675237571539655365563604566) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41290250478434522266309058447227197215569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41290250478434522266309058447227197215569 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41290250478434522266309058447227197215569 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (41290250478434522266309058447227197215569 : Int) * 1 * (40062755638585110169598444740410025000000 : Int) = (41290250478434522266309058447227197215569 : Int) * 10015688909646277542399611185102506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P01LogArgument / pow2z (2 : Int)) = N3.frac (41290250478434522266309058447227197215569) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (41290250478434522266309058447227197215569 : Int) * 3 ≤ (4 : Int) * 40062755638585110169598444740410025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36380271119036873879466603619958508353293 rfl
  have hBridge42 : (q11EdgeS000G036082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt45 : (2 : Int) * 40062755638585110169598444740410025000000 ≤ (41290250478434522266309058447227197215569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43745240158133346459730285860861541646707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41290250478434522266309058447227197215569 : Int) - (Nat.log2 10015688909646277542399611185102506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G036082P01LogDown_exact : rdn (q11EdgeS000G036082P01LogArgument / pow2z q11EdgeS000G036082P01LogK) = q11EdgeS000G036082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogArgument = N3.frac (41290250478434522266309058447227197215569) (10015688909646277542399611185102506250000) := rfl
  have hInt10 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41290250478434522266309058447227197215569 : Int) * 1 * (40062755638585110169598444740410025000000 : Int) = (41290250478434522266309058447227197215569 : Int) * 10015688909646277542399611185102506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P01LogArgument / pow2z q11EdgeS000G036082P01LogK) = N3.frac (41290250478434522266309058447227197215569) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40062755638585110169598444740410025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133199895792 : Int) * 40062755638585110169598444740410025000000 ≤ (41290250478434522266309058447227197215569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37297102750592390486787782836331160044544 rfl
  have hInt18 : (41290250478434522266309058447227197215569 : Int) * 1099511627776 < ((1133199895792 : Int)+1) * 40062755638585110169598444740410025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765652887992719682810661904078864955455 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P01LogArgument / pow2z q11EdgeS000G036082P01LogK)) = N3.frac (1133199895792) 1099511627776 := root129_rdn_cert (1133199895792 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P01LogDown = N3.frac (70824993487) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133199895792 : Int) * 68719476736 = (70824993487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P01LogArgument / pow2z q11EdgeS000G036082P01LogK)) = q11EdgeS000G036082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P01LogUp_exact : rup (q11EdgeS000G036082P01LogArgument / pow2z q11EdgeS000G036082P01LogK) = q11EdgeS000G036082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogArgument = N3.frac (41290250478434522266309058447227197215569) (10015688909646277542399611185102506250000) := rfl
  have hInt10 : (10015688909646277542399611185102506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41290250478434522266309058447227197215569 : Int) * 1 * (40062755638585110169598444740410025000000 : Int) = (41290250478434522266309058447227197215569 : Int) * 10015688909646277542399611185102506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P01LogArgument / pow2z q11EdgeS000G036082P01LogK) = N3.frac (41290250478434522266309058447227197215569) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40062755638585110169598444740410025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133199895793 : Int)-1) * 40062755638585110169598444740410025000000 < (41290250478434522266309058447227197215569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37297102750592390486787782836331160044543 rfl
  have hInt18 : (41290250478434522266309058447227197215569 : Int) * 1099511627776 ≤ (1133199895793 : Int) * 40062755638585110169598444740410025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2765652887992719682810661904078864955456 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P01LogArgument / pow2z q11EdgeS000G036082P01LogK)) = N3.frac (1133199895793) 1099511627776 := root129_rup_cert (1133199895793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P01LogUp = N3.frac (1133199895793) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133199895793 : Int) * 1099511627776 = (1133199895793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P01LogArgument / pow2z q11EdgeS000G036082P01LogK)) = q11EdgeS000G036082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P01LogY_exact : logCoordinate q11EdgeS000G036082P01LogDown = q11EdgeS000G036082P01LogY := by
  have hBridge1 : q11EdgeS000G036082P01LogDown = N3.frac (70824993487) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((70824993487 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (2105516751 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P01LogDown - (1 : Rat)) = N3.frac (2105516751) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((70824993487 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139544470223 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P01LogDown + (1 : Rat)) = N3.frac (139544470223) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2105516751 : Int) * 68719476736 * (139544470223 : Int) = (2105516751 : Int) * 68719476736 * (139544470223 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P01LogDown - (1 : Rat)) / (q11EdgeS000G036082P01LogDown + (1 : Rat))) = N3.frac (2105516751) (139544470223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P01LogDown = ((q11EdgeS000G036082P01LogDown - (1 : Rat)) / (q11EdgeS000G036082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P01LogDown = N3.frac (2105516751) (139544470223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt23 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2105516751 : Int) * 139544470223 = (2105516751 : Int) * 139544470223 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P01LogDown = q11EdgeS000G036082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P01LogH0 : Rat := ((1078003082284715087515342213223785118512474642228662361319603939133449412630703624368304511408148451043305217301388 : Rat) / 1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865)
def q11EdgeS000G036082P01LogH1 : Rat := ((55363190325066790924544776377800962254212853884034908142364523508264662230259832240097985569 : Rat) / 166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555)
def q11EdgeS000G036082P01LogH2 : Rat := ((568639655047840520769640132895216108645810431993075174228309936812128 : Rat) / 2842735918141329151670673179374593930477165330207909794357067370383265)
def q11EdgeS000G036082P01LogH3 : Rat := ((4171767712824001430762221587332481581348927095 : Rat) / 29197203046079273485662347160965805208321874957)
def q11EdgeS000G036082P01LogH4 : Rat := ((214239149675093744731028 : Rat) / 1927793257811955633303171)
def q11EdgeS000G036082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P01LogP1 : Rat := ((4433200788741596001 : Rat) / 19472659169817733669729)
def q11EdgeS000G036082P01LogP2 : Rat := ((19653269233299108896571662204699192001 : Rat) / 379184455143886668644965547545010457250933441)
def q11EdgeS000G036082P01LogP3 : Rat := ((87126888666412551269970258578903342582724260983872788001 : Rat) / 7383729657509945848495255011362581637603026831708856608719655507489)
def q11EdgeS000G036082P01LogP4 : Rat := ((386250991556541343637706322106575473664617810805303822689110529862262384001 : Rat) / 143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481)
def q11EdgeS000G036082P01LogP5 : Rat := ((1712328200420682621889874279508342011118111193655269205011364984500736567408836657575867980001 : Rat) / 2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649)
def q11EdgeS000G036082P01LogP6 : Rat := ((7591094728689447876691601455221039884338457986369648839896601013259150569274443008473484296044871488860689576001 : Rat) / 54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121)
theorem q11EdgeS000G036082P01LogH6_exact : hsum (q11EdgeS000G036082P01LogY ^ 2) 6 0 = q11EdgeS000G036082P01LogH6 := by
  have hBridge1 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt2 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge6 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge8 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P01LogH5_exact : hsum (q11EdgeS000G036082P01LogY ^ 2) 5 1 = q11EdgeS000G036082P01LogH5 := by
  have hBridge1 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt2 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge6 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge8 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4433200788741596001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19472659169817733669729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH6)) = q11EdgeS000G036082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 5 0 q11EdgeS000G036082P01LogH6 q11EdgeS000G036082P01LogH5 q11EdgeS000G036082P01LogH6_exact hBridge32
theorem q11EdgeS000G036082P01LogH4_exact : hsum (q11EdgeS000G036082P01LogY ^ 2) 4 2 = q11EdgeS000G036082P01LogH4 := by
  have hBridge1 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt2 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge6 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge8 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogH4 = N3.frac (214239149675093744731028) (1927793257811955633303171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214199250867995070367019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4433200788741596001 : Int) * (1 : Int) * (214199250867995070367019 : Int) = (4433200788741596001 : Int) * 19472659169817733669729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH5) = N3.frac (4433200788741596001) (214199250867995070367019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214199250867995070367019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1927793257811955633303171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214199250867995070367019 + (4433200788741596001 : Int) * 9) * (1927793257811955633303171 : Int) = (214239149675093744731028 : Int) * 9 * 214199250867995070367019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH5)) = N3.frac (214239149675093744731028) (1927793257811955633303171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1927793257811955633303171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1927793257811955633303171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214239149675093744731028 : Int) * 1927793257811955633303171 = (214239149675093744731028 : Int) * 1927793257811955633303171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH5)) = q11EdgeS000G036082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 4 1 q11EdgeS000G036082P01LogH5 q11EdgeS000G036082P01LogH4 q11EdgeS000G036082P01LogH5_exact hBridge32
theorem q11EdgeS000G036082P01LogH3_exact : hsum (q11EdgeS000G036082P01LogY ^ 2) 3 3 = q11EdgeS000G036082P01LogH3 := by
  have hBridge1 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt2 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge6 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge8 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogH3 = N3.frac (4171767712824001430762221587332481581348927095) (29197203046079273485662347160965805208321874957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P01LogH4 = N3.frac (214239149675093744731028) (1927793257811955633303171) := rfl
  have hInt19 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1927793257811955633303171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4171029006582753355094621022995115029760267851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4433200788741596001 : Int) * (214239149675093744731028 : Int) * (4171029006582753355094621022995115029760267851 : Int) = (105529463035439381085794905338078798379892 : Int) * 19472659169817733669729 * 1927793257811955633303171 := rfl
  have hBridge23 : ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH4) = N3.frac (105529463035439381085794905338078798379892) (4171029006582753355094621022995115029760267851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4171029006582753355094621022995115029760267851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29197203046079273485662347160965805208321874957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4171029006582753355094621022995115029760267851 + (105529463035439381085794905338078798379892 : Int) * 7) * (29197203046079273485662347160965805208321874957 : Int) = (4171767712824001430762221587332481581348927095 : Int) * 7 * 4171029006582753355094621022995115029760267851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH4)) = N3.frac (4171767712824001430762221587332481581348927095) (29197203046079273485662347160965805208321874957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29197203046079273485662347160965805208321874957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29197203046079273485662347160965805208321874957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4171767712824001430762221587332481581348927095 : Int) * 29197203046079273485662347160965805208321874957 = (4171767712824001430762221587332481581348927095 : Int) * 29197203046079273485662347160965805208321874957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH4)) = q11EdgeS000G036082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 3 2 q11EdgeS000G036082P01LogH4 q11EdgeS000G036082P01LogH3 q11EdgeS000G036082P01LogH4_exact hBridge32
theorem q11EdgeS000G036082P01LogH2_exact : hsum (q11EdgeS000G036082P01LogY ^ 2) 2 4 = q11EdgeS000G036082P01LogH2 := by
  have hBridge1 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt2 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge6 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge8 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogH2 = N3.frac (568639655047840520769640132895216108645810431993075174228309936812128) (2842735918141329151670673179374593930477165330207909794357067370383265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P01LogH3 = N3.frac (4171767712824001430762221587332481581348927095) (29197203046079273485662347160965805208321874957) := rfl
  have hInt19 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29197203046079273485662347160965805208321874957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (568547183628265830334134635874918786095433066041581958871413474076653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4433200788741596001 : Int) * (4171767712824001430762221587332481581348927095 : Int) * (568547183628265830334134635874918786095433066041581958871413474076653 : Int) = (18494283914938087101099404059464510075473190298643071379292547095 : Int) * 19472659169817733669729 * 29197203046079273485662347160965805208321874957 := rfl
  have hBridge23 : ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH3) = N3.frac (18494283914938087101099404059464510075473190298643071379292547095) (568547183628265830334134635874918786095433066041581958871413474076653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (568547183628265830334134635874918786095433066041581958871413474076653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2842735918141329151670673179374593930477165330207909794357067370383265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 568547183628265830334134635874918786095433066041581958871413474076653 + (18494283914938087101099404059464510075473190298643071379292547095 : Int) * 5) * (2842735918141329151670673179374593930477165330207909794357067370383265 : Int) = (568639655047840520769640132895216108645810431993075174228309936812128 : Int) * 5 * 568547183628265830334134635874918786095433066041581958871413474076653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH3)) = N3.frac (568639655047840520769640132895216108645810431993075174228309936812128) (2842735918141329151670673179374593930477165330207909794357067370383265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2842735918141329151670673179374593930477165330207909794357067370383265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2842735918141329151670673179374593930477165330207909794357067370383265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (568639655047840520769640132895216108645810431993075174228309936812128 : Int) * 2842735918141329151670673179374593930477165330207909794357067370383265 = (568639655047840520769640132895216108645810431993075174228309936812128 : Int) * 2842735918141329151670673179374593930477165330207909794357067370383265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH3)) = q11EdgeS000G036082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 2 3 q11EdgeS000G036082P01LogH3 q11EdgeS000G036082P01LogH2 q11EdgeS000G036082P01LogH3_exact hBridge32
theorem q11EdgeS000G036082P01LogH1_exact : hsum (q11EdgeS000G036082P01LogY ^ 2) 1 5 = q11EdgeS000G036082P01LogH1 := by
  have hBridge1 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt2 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge6 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge8 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogH1 = N3.frac (55363190325066790924544776377800962254212853884034908142364523508264662230259832240097985569) (166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P01LogH2 = N3.frac (568639655047840520769640132895216108645810431993075174228309936812128) (2842735918141329151670673179374593930477165330207909794357067370383265) := rfl
  have hInt19 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2842735918141329151670673179374593930477165330207909794357067370383265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55355627643764987417539072986808414196195724580320269634920416524526610683356776337658685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4433200788741596001 : Int) * (568639655047840520769640132895216108645810431993075174228309936812128 : Int) * (55355627643764987417539072986808414196195724580320269634920416524526610683356776337658685185 : Int) = (2520893767267835668567796997516019339043101238212835814702327912683848967685300813100128 : Int) * 19472659169817733669729 * 2842735918141329151670673179374593930477165330207909794357067370383265 := rfl
  have hBridge23 : ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH2) = N3.frac (2520893767267835668567796997516019339043101238212835814702327912683848967685300813100128) (55355627643764987417539072986808414196195724580320269634920416524526610683356776337658685185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55355627643764987417539072986808414196195724580320269634920416524526610683356776337658685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55355627643764987417539072986808414196195724580320269634920416524526610683356776337658685185 + (2520893767267835668567796997516019339043101238212835814702327912683848967685300813100128 : Int) * 3) * (166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555 : Int) = (55363190325066790924544776377800962254212853884034908142364523508264662230259832240097985569 : Int) * 3 * 55355627643764987417539072986808414196195724580320269634920416524526610683356776337658685185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH2)) = N3.frac (55363190325066790924544776377800962254212853884034908142364523508264662230259832240097985569) (166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55363190325066790924544776377800962254212853884034908142364523508264662230259832240097985569 : Int) * 166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555 = (55363190325066790924544776377800962254212853884034908142364523508264662230259832240097985569 : Int) * 166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH2)) = q11EdgeS000G036082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 1 4 q11EdgeS000G036082P01LogH2 q11EdgeS000G036082P01LogH1 q11EdgeS000G036082P01LogH2_exact hBridge32
theorem q11EdgeS000G036082P01LogH0_exact : hsum (q11EdgeS000G036082P01LogY ^ 2) 0 6 = q11EdgeS000G036082P01LogH0 := by
  have hBridge1 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt2 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge6 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge8 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P01LogH0 = N3.frac (1078003082284715087515342213223785118512474642228662361319603939133449412630703624368304511408148451043305217301388) (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P01LogH1 = N3.frac (55363190325066790924544776377800962254212853884034908142364523508264662230259832240097985569) (166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555) := rfl
  have hInt19 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4433200788741596001 : Int) * (55363190325066790924544776377800962254212853884034908142364523508264662230259832240097985569 : Int) * (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 : Int) = (81812046338779064742331524462298836826583712980036204413145209140954431476580429897042209200630322106042036523 : Int) * 19472659169817733669729 * 166066882931294962252617218960425242588587173740960808904761249573579832050070329012976055555 := rfl
  have hBridge23 : ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH1) = N3.frac (81812046338779064742331524462298836826583712980036204413145209140954431476580429897042209200630322106042036523) (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 + (81812046338779064742331524462298836826583712980036204413145209140954431476580429897042209200630322106042036523 : Int) * 1) * (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 : Int) = (1078003082284715087515342213223785118512474642228662361319603939133449412630703624368304511408148451043305217301388 : Int) * 1 * 1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH1)) = N3.frac (1078003082284715087515342213223785118512474642228662361319603939133449412630703624368304511408148451043305217301388) (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1078003082284715087515342213223785118512474642228662361319603939133449412630703624368304511408148451043305217301388 : Int) * 1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 = (1078003082284715087515342213223785118512474642228662361319603939133449412630703624368304511408148451043305217301388 : Int) * 1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P01LogY ^ 2) * q11EdgeS000G036082P01LogH1)) = q11EdgeS000G036082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 0 5 q11EdgeS000G036082P01LogH1 q11EdgeS000G036082P01LogH0 q11EdgeS000G036082P01LogH1_exact hBridge32
theorem q11EdgeS000G036082P01LogP0_exact : (q11EdgeS000G036082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P01LogP0 := by
  have hBridge1 : q11EdgeS000G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P01LogP1_exact : (q11EdgeS000G036082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P01LogP1 := by
  have hBridge1 : q11EdgeS000G036082P01LogP1 = N3.frac (4433200788741596001) (19472659169817733669729) := rfl
  have hBridge2 : q11EdgeS000G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt4 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge8 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge10 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4433200788741596001 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 1 * 19472659169817733669729 := rfl
  have hBridge15 : (q11EdgeS000G036082P01LogP0 * (q11EdgeS000G036082P01LogY ^ 2)) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4433200788741596001 : Int) * 19472659169817733669729 = (4433200788741596001 : Int) * 19472659169817733669729 := rfl
  have hBridge19 : (q11EdgeS000G036082P01LogP0 * (q11EdgeS000G036082P01LogY ^ 2)) = q11EdgeS000G036082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 0 q11EdgeS000G036082P01LogP0 q11EdgeS000G036082P01LogP1 q11EdgeS000G036082P01LogP0_exact hBridge19
theorem q11EdgeS000G036082P01LogP2_exact : (q11EdgeS000G036082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P01LogP2 := by
  have hBridge1 : q11EdgeS000G036082P01LogP2 = N3.frac (19653269233299108896571662204699192001) (379184455143886668644965547545010457250933441) := rfl
  have hBridge2 : q11EdgeS000G036082P01LogP1 = N3.frac (4433200788741596001) (19472659169817733669729) := rfl
  have hBridge3 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt4 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge8 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge10 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge9.trans hBridge8
  have hInt11 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (379184455143886668644965547545010457250933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4433200788741596001 : Int) * (4433200788741596001 : Int) * (379184455143886668644965547545010457250933441 : Int) = (19653269233299108896571662204699192001 : Int) * 19472659169817733669729 * 19472659169817733669729 := rfl
  have hBridge15 : (q11EdgeS000G036082P01LogP1 * (q11EdgeS000G036082P01LogY ^ 2)) = N3.frac (19653269233299108896571662204699192001) (379184455143886668644965547545010457250933441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (379184455143886668644965547545010457250933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (379184455143886668644965547545010457250933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19653269233299108896571662204699192001 : Int) * 379184455143886668644965547545010457250933441 = (19653269233299108896571662204699192001 : Int) * 379184455143886668644965547545010457250933441 := rfl
  have hBridge19 : (q11EdgeS000G036082P01LogP1 * (q11EdgeS000G036082P01LogY ^ 2)) = q11EdgeS000G036082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 1 q11EdgeS000G036082P01LogP1 q11EdgeS000G036082P01LogP2 q11EdgeS000G036082P01LogP1_exact hBridge19
theorem q11EdgeS000G036082P01LogP3_exact : (q11EdgeS000G036082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P01LogP3 := by
  have hBridge1 : q11EdgeS000G036082P01LogP3 = N3.frac (87126888666412551269970258578903342582724260983872788001) (7383729657509945848495255011362581637603026831708856608719655507489) := rfl
  have hBridge2 : q11EdgeS000G036082P01LogP2 = N3.frac (19653269233299108896571662204699192001) (379184455143886668644965547545010457250933441) := rfl
  have hBridge3 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt4 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge8 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge10 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge9.trans hBridge8
  have hInt11 : (379184455143886668644965547545010457250933441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7383729657509945848495255011362581637603026831708856608719655507489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19653269233299108896571662204699192001 : Int) * (4433200788741596001 : Int) * (7383729657509945848495255011362581637603026831708856608719655507489 : Int) = (87126888666412551269970258578903342582724260983872788001 : Int) * 379184455143886668644965547545010457250933441 * 19472659169817733669729 := rfl
  have hBridge15 : (q11EdgeS000G036082P01LogP2 * (q11EdgeS000G036082P01LogY ^ 2)) = N3.frac (87126888666412551269970258578903342582724260983872788001) (7383729657509945848495255011362581637603026831708856608719655507489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7383729657509945848495255011362581637603026831708856608719655507489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7383729657509945848495255011362581637603026831708856608719655507489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87126888666412551269970258578903342582724260983872788001 : Int) * 7383729657509945848495255011362581637603026831708856608719655507489 = (87126888666412551269970258578903342582724260983872788001 : Int) * 7383729657509945848495255011362581637603026831708856608719655507489 := rfl
  have hBridge19 : (q11EdgeS000G036082P01LogP2 * (q11EdgeS000G036082P01LogY ^ 2)) = q11EdgeS000G036082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 2 q11EdgeS000G036082P01LogP2 q11EdgeS000G036082P01LogP3 q11EdgeS000G036082P01LogP2_exact hBridge19
theorem q11EdgeS000G036082P01LogP4_exact : (q11EdgeS000G036082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P01LogP4 := by
  have hBridge1 : q11EdgeS000G036082P01LogP4 = N3.frac (386250991556541343637706322106575473664617810805303822689110529862262384001) (143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481) := rfl
  have hBridge2 : q11EdgeS000G036082P01LogP3 = N3.frac (87126888666412551269970258578903342582724260983872788001) (7383729657509945848495255011362581637603026831708856608719655507489) := rfl
  have hBridge3 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt4 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge8 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge10 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge9.trans hBridge8
  have hInt11 : (7383729657509945848495255011362581637603026831708856608719655507489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87126888666412551269970258578903342582724260983872788001 : Int) * (4433200788741596001 : Int) * (143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481 : Int) = (386250991556541343637706322106575473664617810805303822689110529862262384001 : Int) * 7383729657509945848495255011362581637603026831708856608719655507489 * 19472659169817733669729 := rfl
  have hBridge15 : (q11EdgeS000G036082P01LogP3 * (q11EdgeS000G036082P01LogY ^ 2)) = N3.frac (386250991556541343637706322106575473664617810805303822689110529862262384001) (143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386250991556541343637706322106575473664617810805303822689110529862262384001 : Int) * 143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481 = (386250991556541343637706322106575473664617810805303822689110529862262384001 : Int) * 143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481 := rfl
  have hBridge19 : (q11EdgeS000G036082P01LogP3 * (q11EdgeS000G036082P01LogY ^ 2)) = q11EdgeS000G036082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 3 q11EdgeS000G036082P01LogP3 q11EdgeS000G036082P01LogP4 q11EdgeS000G036082P01LogP3_exact hBridge19
theorem q11EdgeS000G036082P01LogP5_exact : (q11EdgeS000G036082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P01LogP5 := by
  have hBridge1 : q11EdgeS000G036082P01LogP5 = N3.frac (1712328200420682621889874279508342011118111193655269205011364984500736567408836657575867980001) (2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649) := rfl
  have hBridge2 : q11EdgeS000G036082P01LogP4 = N3.frac (386250991556541343637706322106575473664617810805303822689110529862262384001) (143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481) := rfl
  have hBridge3 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt4 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge8 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge10 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge9.trans hBridge8
  have hInt11 : (143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386250991556541343637706322106575473664617810805303822689110529862262384001 : Int) * (4433200788741596001 : Int) * (2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649 : Int) = (1712328200420682621889874279508342011118111193655269205011364984500736567408836657575867980001 : Int) * 143780851022766201084517072693008868042066817091740960090702380583186001774952665812100481 * 19472659169817733669729 := rfl
  have hBridge15 : (q11EdgeS000G036082P01LogP4 * (q11EdgeS000G036082P01LogY ^ 2)) = N3.frac (1712328200420682621889874279508342011118111193655269205011364984500736567408836657575867980001) (2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1712328200420682621889874279508342011118111193655269205011364984500736567408836657575867980001 : Int) * 2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649 = (1712328200420682621889874279508342011118111193655269205011364984500736567408836657575867980001 : Int) * 2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649 := rfl
  have hBridge19 : (q11EdgeS000G036082P01LogP4 * (q11EdgeS000G036082P01LogY ^ 2)) = q11EdgeS000G036082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 4 q11EdgeS000G036082P01LogP4 q11EdgeS000G036082P01LogP5 q11EdgeS000G036082P01LogP4_exact hBridge19
theorem q11EdgeS000G036082P01LogP6_exact : (q11EdgeS000G036082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P01LogP6 := by
  have hBridge1 : q11EdgeS000G036082P01LogP6 = N3.frac (7591094728689447876691601455221039884338457986369648839896601013259150569274443008473484296044871488860689576001) (54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121) := rfl
  have hBridge2 : q11EdgeS000G036082P01LogP5 = N3.frac (1712328200420682621889874279508342011118111193655269205011364984500736567408836657575867980001) (2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649) := rfl
  have hBridge3 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hInt4 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge8 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge10 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge9.trans hBridge8
  have hInt11 : (2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1712328200420682621889874279508342011118111193655269205011364984500736567408836657575867980001 : Int) * (4433200788741596001 : Int) * (54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121 : Int) = (7591094728689447876691601455221039884338457986369648839896601013259150569274443008473484296044871488860689576001 : Int) * 2799795507112665736235324368050189142014670281858915130169326737465736255062927386853006413503760573301816039649 * 19472659169817733669729 := rfl
  have hBridge15 : (q11EdgeS000G036082P01LogP5 * (q11EdgeS000G036082P01LogY ^ 2)) = N3.frac (7591094728689447876691601455221039884338457986369648839896601013259150569274443008473484296044871488860689576001) (54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7591094728689447876691601455221039884338457986369648839896601013259150569274443008473484296044871488860689576001 : Int) * 54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121 = (7591094728689447876691601455221039884338457986369648839896601013259150569274443008473484296044871488860689576001 : Int) * 54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121 := rfl
  have hBridge19 : (q11EdgeS000G036082P01LogP5 * (q11EdgeS000G036082P01LogY ^ 2)) = q11EdgeS000G036082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01LogY ^ 2) 5 q11EdgeS000G036082P01LogP5 q11EdgeS000G036082P01LogP6 q11EdgeS000G036082P01LogP5_exact hBridge19
def q11EdgeS000G036082P01LogPositive : QI := ⟨((389357312611 : Rat) / 274877906944), ((778714625223 : Rat) / 549755813888)⟩
theorem q11EdgeS000G036082P01LogPositive_exact : logPos q11EdgeS000G036082P01LogArgument q11EdgeS000G036082P01LogK = q11EdgeS000G036082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P01LogArgument q11EdgeS000G036082P01LogK q11EdgeS000G036082P01LogDown q11EdgeS000G036082P01LogUp q11EdgeS000G036082P01LogY q11EdgeS000G036082P01LogH0 q11EdgeS000G036082P01LogP6 q11EdgeS000G036082P01LogPositive
    q11EdgeS000G036082P01LogDown_exact q11EdgeS000G036082P01LogUp_exact q11EdgeS000G036082P01LogY_exact q11EdgeS000G036082P01LogH0_exact q11EdgeS000G036082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P01LogDown = N3.frac (70824993487) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G036082P01LogUp = N3.frac (1133199895793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P01LogY = N3.frac (2105516751) (139544470223) := rfl
  have hBridge7 : q11EdgeS000G036082P01LogH0 = N3.frac (1078003082284715087515342213223785118512474642228662361319603939133449412630703624368304511408148451043305217301388) (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865) := rfl
  have hBridge8 : q11EdgeS000G036082P01LogP6 = N3.frac (7591094728689447876691601455221039884338457986369648839896601013259150569274443008473484296044871488860689576001) (54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (70824993487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70824993486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (139544470223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139544470222 rfl
  have hInt15 : (0 : Int) * 139544470223 ≤ (2105516751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2105516751 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G036082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2105516751 : Int) * (1078003082284715087515342213223785118512474642228662361319603939133449412630703624368304511408148451043305217301388 : Int) * (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 : Int) = (2269753547380098968025983999440093278652535561675180574081640558531062162705057458023876942238727161566382561433767449550388 : Int) * 139544470223 * 1077921270238376308450599881699322819675648058515682325115190793924308458199227043938407469198947820721199175264865 := rfl
  have hBridge21 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0) = N3.frac (2269753547380098968025983999440093278652535561675180574081640558531062162705057458023876942238727161566382561433767449550388) (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2269753547380098968025983999440093278652535561675180574081640558531062162705057458023876942238727161566382561433767449550388 : Int) * (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 : Int) = (4539507094760197936051967998880186557305071123350361148163281117062124325410114916047753884477454323132765122867534899100776 : Int) * 1 * 150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) = N3.frac (4539507094760197936051967998880186557305071123350361148163281117062124325410114916047753884477454323132765122867534899100776) (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7607889672605862720364635382897402211877932230841940864482900404965200983477553064318138159874582439486254259228085551950610306248446394954851983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2105516751 : Int) * (7591094728689447876691601455221039884338457986369648839896601013259150569274443008473484296044871488860689576001 : Int) * (7607889672605862720364635382897402211877932230841940864482900404965200983477553064318138159874582439486254259228085551950610306248446394954851983 : Int) = (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751 : Int) * 139544470223 * 54519463655191942219256931270749077613042551404104024339823018262097150184667931112835854561002574106897107663170246324083250135085121 := rfl
  have hBridge31 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) = N3.frac (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751) (7607889672605862720364635382897402211877932230841940864482900404965200983477553064318138159874582439486254259228085551950610306248446394954851983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (139544470223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2105516751 : Int) * (2105516751 : Int) * (19472659169817733669729 : Int) = (4433200788741596001 : Int) * 139544470223 * 139544470223 := rfl
  have hBridge36 : (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) = N3.frac (4433200788741596001) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G036082P01LogY ^ 2) = (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogY) := pow_two q11EdgeS000G036082P01LogY
  have hBridge38 : (q11EdgeS000G036082P01LogY ^ 2) = N3.frac (4433200788741596001) (19472659169817733669729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19472659169817733669729 - (4433200788741596001 : Int) * 1) * (19472659169817733669729 : Int) = (19468225969028992073728 : Int) * 1 * 19472659169817733669729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2)) = N3.frac (19468225969028992073728) (19472659169817733669729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7607889672605862720364635382897402211877932230841940864482900404965200983477553064318138159874582439486254259228085551950610306248446394954851983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19472659169817733669729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7606157638875742693587907867199281500559415530479932600966807274942279122819007652183049088480668731302262268370938333898904467586389894030688256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19468225969028992073728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751 : Int) * 19472659169817733669729 * (7606157638875742693587907867199281500559415530479932600966807274942279122819007652183049088480668731302262268370938333898904467586389894030688256 : Int) = (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751 : Int) * 7607889672605862720364635382897402211877932230841940864482900404965200983477553064318138159874582439486254259228085551950610306248446394954851983 * (19468225969028992073728 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))) = N3.frac (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751) (7606157638875742693587907867199281500559415530479932600966807274942279122819007652183049088480668731302262268370938333898904467586389894030688256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7606157638875742693587907867199281500559415530479932600966807274942279122819007652183049088480668731302262268370938333898904467586389894030688256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751 : Int) * (3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128 : Int) = (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751 : Int) * 1 * 7606157638875742693587907867199281500559415530479932600966807274942279122819007652183049088480668731302262268370938333898904467586389894030688256 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2)))) = N3.frac (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751) (3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G036082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G036082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G036082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G036082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133199895793 : Int) * 68719476736 - (70824993487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS000G036082P01LogUp - q11EdgeS000G036082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133199895792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70824993487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1133199895792 : Int) = (1 : Int) * 1099511627776 * (70824993487 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G036082P01LogUp - q11EdgeS000G036082P01LogDown) / q11EdgeS000G036082P01LogDown) = N3.frac (1) (1133199895792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4539507094760197936051967998880186557305071123350361148163281117062124325410114916047753884477454323132765122867534899100776 : Int) * 3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128 - (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751 : Int) * 150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895) * (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) = (44188074954400919505297442212011823348356355158064524362383367989659709933347530391478433091562164797422935809030624766843638491566186110006297329 : Int) * 150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 * 3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) = N3.frac (44188074954400919505297442212011823348356355158064524362383367989659709933347530391478433091562164797422935809030624766843638491566186110006297329) (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G036082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((44188074954400919505297442212011823348356355158064524362383367989659709933347530391478433091562164797422935809030624766843638491566186110006297329 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280) * (139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 : Int) = (197790142348543875527955292881005032539219913606078598147774586917858584676353839274471172938534232492242830126081416969448890252308872057745983515755220209862177 : Int) * 1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) + ((q11EdgeS000G036082P01LogK : Rat) * L2.lo)) = N3.frac (197790142348543875527955292881005032539219913606078598147774586917858584676353839274471172938534232492242830126081416969448890252308872057745983515755220209862177) (139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4539507094760197936051967998880186557305071123350361148163281117062124325410114916047753884477454323132765122867534899100776 : Int) * 3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128 + (15983177109683432781315549324983875884113725843811025310390010541380714627638525670535756124657919967438491807681193092751 : Int) * 150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895) * (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) = (44188074954400919505309749258386279591597968131044761946814135558559444422836530699595296241825446462189248341246611365218566130258100628687715599 : Int) * 150417952597517438886453398458278475849492869019769393795564146787734390961049078434479413731673363831560120697600112130614895 * 3803078819437871346793953933599640750279707765239966300483403637471139561409503826091524544240334365651131134185469166949452233793194947015344128 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) = N3.frac (44188074954400919505309749258386279591597968131044761946814135558559444422836530699595296241825446462189248341246611365218566130258100628687715599) (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133199895792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((44188074954400919505309749258386279591597968131044761946814135558559444422836530699595296241825446462189248341246611365218566130258100628687715599 : Int) * 1133199895792 + (1 : Int) * 1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280) * (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) = (44188074955692999879584980560000271599210693879513357328064377806186831063483456025819663845279502383714829175268331307326576504831948337478663439 : Int) * 1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 * 1133199895792 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) + ((q11EdgeS000G036082P01LogUp - q11EdgeS000G036082P01LogDown) / q11EdgeS000G036082P01LogDown)) = N3.frac (44188074955692999879584980560000271599210693879513357328064377806186831063483456025819663845279502383714829175268331307326576504831948337478663439) (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G036082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((44188074955692999879584980560000271599210693879513357328064377806186831063483456025819663845279502383714829175268331307326576504831948337478663439 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280) * (139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 : Int) = (197790142348667097915003624050033849638589504675330665364971660358006165317290514006221089798733460352920775002304291038856764263023266959596058696764585302063583 : Int) * 1464185345483580468515672264435861688857687489617387025686110400426388731142658973045236949532528730775685486661405629275539110010380054600907489280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) + ((q11EdgeS000G036082P01LogUp - q11EdgeS000G036082P01LogDown) / q11EdgeS000G036082P01LogDown)) + ((q11EdgeS000G036082P01LogK : Rat) * L2.hi)) = N3.frac (197790142348667097915003624050033849638589504675330665364971660358006165317290514006221089798733460352920775002304291038856764263023266959596058696764585302063583) (139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557429250444 : Int) * 139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 ≤ (197790142348543875527955292881005032539219913606078598147774586917858584676353839274471172938534232492242830126081416969448890252308872057745983515755220209862177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121551486520976613882508502607513679959388840825075083562968398091224400222226464424061241700890239182061077077714284687729961265254718784453514914894561885028352 rfl
  have hInt114 : (197790142348543875527955292881005032539219913606078598147774586917858584676353839274471172938534232492242830126081416969448890252308872057745983515755220209862177 : Int) * 1099511627776 < ((1557429250444 : Int)+1) * 139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18084109323633645032026282132539657982514034085030338045585526509986072947353897232627157569408597599982903202342251917679576051103852706874485085105438114971647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) + ((q11EdgeS000G036082P01LogK : Rat) * L2.lo))) = N3.frac (1557429250444) 1099511627776 := root129_rdn_cert (1557429250444 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557429250446 : Int)-1) * 139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 < (197790142348667097915003624050033849638589504675330665364971660358006165317290514006221089798733460352920775002304291038856764263023266959596058696764585302063583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117400338038321258611165403847102162006298734748290420314496973674522542695645338677692895182928716158228203417370506074430427116948063472710370141534796180881407 rfl
  have hInt118 : (197790142348667097915003624050033849638589504675330665364971660358006165317290514006221089798733460352920775002304291038856764263023266959596058696764585302063583 : Int) * 1099511627776 ≤ (1557429250446 : Int) * 139635595844610258914534784740053337941902874910105421608553924601210473169580361656688399270298836782043980280056536605409537316358571491328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22235257806289000303369380892951175935604140161815001294056950926687930473935022978995504087370120623815776862686030530979110199410508018617629858465203819118592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) + ((q11EdgeS000G036082P01LogUp - q11EdgeS000G036082P01LogDown) / q11EdgeS000G036082P01LogDown)) + ((q11EdgeS000G036082P01LogK : Rat) * L2.hi))) = N3.frac (1557429250446) 1099511627776 := root129_rup_cert (1557429250446 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G036082P01LogPositive.lo = N3.frac (389357312611) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G036082P01LogPositive.hi = N3.frac (778714625223) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557429250444 : Int) * 274877906944 = (389357312611 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) + ((q11EdgeS000G036082P01LogK : Rat) * L2.lo))) = q11EdgeS000G036082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557429250446 : Int) * 549755813888 = (778714625223 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P01LogY * q11EdgeS000G036082P01LogP6) / ((1 : Rat) - (q11EdgeS000G036082P01LogY ^ 2))))) + ((q11EdgeS000G036082P01LogUp - q11EdgeS000G036082P01LogDown) / q11EdgeS000G036082P01LogDown)) + ((q11EdgeS000G036082P01LogK : Rat) * L2.hi))) = q11EdgeS000G036082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G036082P01LogValue : QI := ⟨((389357312611 : Rat) / 274877906944), ((778714625223 : Rat) / 549755813888)⟩
theorem q11EdgeS000G036082P01LogValue_exact : logI q11EdgeS000G036082P01LogArgument = q11EdgeS000G036082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P01LogArgument q11EdgeS000G036082P01LogK q11EdgeS000G036082P01LogPositive q11EdgeS000G036082P01LogValue q11EdgeS000G036082P01LogK_exact q11EdgeS000G036082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P01LogArgument = N3.frac (41290250478434522266309058447227197215569) (10015688909646277542399611185102506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10015688909646277542399611185102506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10015688909646277542399611185102506249999 rfl
  have hInt7 : (0 : Int) * 10015688909646277542399611185102506250000 < (41290250478434522266309058447227197215569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41290250478434522266309058447227197215568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P01LogPositive.lo = N3.frac (389357312611) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G036082P01LogPositive.hi = N3.frac (778714625223) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G036082P01LogValue.lo = N3.frac (389357312611) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G036082P01LogValue.hi = N3.frac (778714625223) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389357312611 : Int) * 274877906944 = (389357312611 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G036082P01LogPositive.lo = q11EdgeS000G036082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778714625223 : Int) * 549755813888 = (778714625223 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G036082P01LogPositive.hi = q11EdgeS000G036082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P01AtanMagnitude : Rat := ((203098817069820076663 : Rat) / 6412564485000000000)
def q11EdgeS000G036082P01AtanReduced : Rat := ((6412564485000000000 : Rat) / 203098817069820076663)
def q11EdgeS000G036082P01AtanRatio : Rat := ((6412564485000000000 : Rat) / 203098817069820076663)
def q11EdgeS000G036082P01AtanDown : Rat := ((17357780111 : Rat) / 549755813888)
def q11EdgeS000G036082P01AtanUp : Rat := ((34715560223 : Rat) / 1099511627776)
def q11EdgeS000G036082P01AtanIndex : Nat := 0
theorem q11EdgeS000G036082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P01AtanArgument = q11EdgeS000G036082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P01AtanArgument = N3.frac (203098817069820076663) (6412564485000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6412564485000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6412564484999999999 rfl
  have hInt5 : (0 : Int) * 6412564485000000000 ≤ (203098817069820076663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203098817069820076663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P01AtanMagnitude = N3.frac (203098817069820076663) (6412564485000000000) := rfl
  have hInt8 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (203098817069820076663 : Int) * 6412564485000000000 = (203098817069820076663 : Int) * 6412564485000000000 := rfl
  have hBridge11 : q11EdgeS000G036082P01AtanArgument = q11EdgeS000G036082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P01AtanMagnitude = q11EdgeS000G036082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P01AtanMagnitude = N3.frac (203098817069820076663) (6412564485000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6412564485000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6412564484999999999 rfl
  have hInt5 : (1 : Int) * 6412564485000000000 < (203098817069820076663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196686252584820076662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6412564485000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6412564485000000000 * (203098817069820076663 : Int) = (6412564485000000000 : Int) * 1 * (203098817069820076663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P01AtanMagnitude) = N3.frac (6412564485000000000) (203098817069820076663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P01AtanReduced = N3.frac (6412564485000000000) (203098817069820076663) := rfl
  have hInt14 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6412564485000000000 : Int) * 203098817069820076663 = (6412564485000000000 : Int) * 203098817069820076663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P01AtanMagnitude) = q11EdgeS000G036082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P01AtanIndex_exact : atIdx q11EdgeS000G036082P01AtanReduced = q11EdgeS000G036082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P01AtanReduced = N3.frac (6412564485000000000) (203098817069820076663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (203098817069820076663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203098817069820076662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6412564485000000000 : Int) * 8 < (1 : Int) * 203098817069820076663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151798301189820076662 rfl
  have hBridge13 : q11EdgeS000G036082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P01AtanIndex]
theorem q11EdgeS000G036082P01AtanRatio_exact : (q11EdgeS000G036082P01AtanReduced - (q11EdgeS000G036082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P01AtanReduced * ((q11EdgeS000G036082P01AtanIndex : Rat) / 4)) = q11EdgeS000G036082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P01AtanReduced = N3.frac (6412564485000000000) (203098817069820076663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6412564485000000000 : Int) * 1 - (0 : Int) * 203098817069820076663) * (203098817069820076663 : Int) = (6412564485000000000 : Int) * 203098817069820076663 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P01AtanReduced - ((q11EdgeS000G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (6412564485000000000) (203098817069820076663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6412564485000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 203098817069820076663 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P01AtanReduced * ((q11EdgeS000G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P01AtanReduced * ((q11EdgeS000G036082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6412564485000000000 : Int) * 1 * (203098817069820076663 : Int) = (6412564485000000000 : Int) * 203098817069820076663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P01AtanReduced - ((q11EdgeS000G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P01AtanReduced * ((q11EdgeS000G036082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6412564485000000000) (203098817069820076663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P01AtanRatio = N3.frac (6412564485000000000) (203098817069820076663) := rfl
  have hInt35 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (203098817069820076663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6412564485000000000 : Int) * 203098817069820076663 = (6412564485000000000 : Int) * 203098817069820076663 := rfl
  have hBridge38 : ((q11EdgeS000G036082P01AtanReduced - ((q11EdgeS000G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P01AtanReduced * ((q11EdgeS000G036082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P01AtanDown_exact : rdn q11EdgeS000G036082P01AtanRatio = q11EdgeS000G036082P01AtanDown := by
  have hBridge1 : q11EdgeS000G036082P01AtanRatio = N3.frac (6412564485000000000) (203098817069820076663) := rfl
  have hInt2 : 0 < (203098817069820076663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34715560222 : Int) * 203098817069820076663 ≤ (6412564485000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116616685260966700814 rfl
  have hInt4 : (6412564485000000000 : Int) * 1099511627776 < ((34715560222 : Int)+1) * 203098817069820076663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86482131808853375848 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P01AtanRatio) = N3.frac (34715560222) 1099511627776 := root129_rdn_cert (34715560222 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34715560222 : Int) * 549755813888 = (17357780111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P01AtanRatio) = q11EdgeS000G036082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P01AtanUp_exact : rup q11EdgeS000G036082P01AtanRatio = q11EdgeS000G036082P01AtanUp := by
  have hBridge1 : q11EdgeS000G036082P01AtanRatio = N3.frac (6412564485000000000) (203098817069820076663) := rfl
  have hInt2 : 0 < (203098817069820076663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34715560223 : Int)-1) * 203098817069820076663 < (6412564485000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116616685260966700813 rfl
  have hInt4 : (6412564485000000000 : Int) * 1099511627776 ≤ (34715560223 : Int) * 203098817069820076663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86482131808853375849 rfl
  have hBridge5 : (rup q11EdgeS000G036082P01AtanRatio) = N3.frac (34715560223) 1099511627776 := root129_rup_cert (34715560223 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P01AtanUp = N3.frac (34715560223) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34715560223 : Int) * 1099511627776 = (34715560223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P01AtanRatio) = q11EdgeS000G036082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P01AtanH0 : Rat := ((1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211 : Rat) / (495 * 2 ^ 390))
def q11EdgeS000G036082P01AtanH1 : Rat := ((1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189 : Rat) / (495 * 2 ^ 312))
def q11EdgeS000G036082P01AtanH2 : Rat := ((2731146917620119023893593900825717736389186783331276939019349749704727731 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G036082P01AtanH3 : Rat := ((9036035473802574623549094789899829156357351939199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G036082P01AtanH4 : Rat := ((3321834371166793785891095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G036082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P01AtanP1 : Rat := ((301292530381827172321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G036082P01AtanP2 : Rat := ((90777188863884249688472113782650628527041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G036082P01AtanP3 : Rat := ((27350488933748708550937768615220710331493616982463442315232161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G036082P01AtanP4 : Rat := ((8240498018029310634714745871024565907363954246688614492539996149038323541268215681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G036082P01AtanP5 : Rat := ((2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G036082P01AtanP6 : Rat := ((748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G036082P01AtanH6_exact : hsum (-q11EdgeS000G036082P01AtanDown ^ 2) 6 0 = q11EdgeS000G036082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge8 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (-301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P01AtanH5_exact : hsum (-q11EdgeS000G036082P01AtanDown ^ 2) 5 1 = q11EdgeS000G036082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge8 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (-301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-301292530381827172321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH6)) = q11EdgeS000G036082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P01AtanDown ^ 2) 5 0 q11EdgeS000G036082P01AtanH6 q11EdgeS000G036082P01AtanH5 q11EdgeS000G036082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a4ed9acbc5b4f854 : q11EdgeS000G036082P01AtanH4 = N3.frac (3321834371166793785891095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanH4_exact : hsum (-q11EdgeS000G036082P01AtanDown ^ 2) 4 2 = q11EdgeS000G036082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge8 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (-301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P01AtanH4 = N3.frac (3321834371166793785891095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4ed9acbc5b4f854
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-301292530381827172321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-301292530381827172321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH5) = N3.frac (-301292530381827172321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-301292530381827172321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321834371166793785891095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH5)) = N3.frac (3321834371166793785891095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321834371166793785891095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321834371166793785891095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH5)) = q11EdgeS000G036082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P01AtanDown ^ 2) 4 1 q11EdgeS000G036082P01AtanH5 q11EdgeS000G036082P01AtanH4 q11EdgeS000G036082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_672ad042d134d04c : q11EdgeS000G036082P01AtanH3 = N3.frac (9036035473802574623549094789899829156357351939199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanH3_exact : hsum (-q11EdgeS000G036082P01AtanDown ^ 2) 3 3 = q11EdgeS000G036082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge8 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (-301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P01AtanH3 = N3.frac (9036035473802574623549094789899829156357351939199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_672ad042d134d04c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P01AtanH4 = N3.frac (3321834371166793785891095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4ed9acbc5b4f854
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-301292530381827172321 : Int) * (3321834371166793785891095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1000843883198168976600730361738861109104381495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH4) = N3.frac (-1000843883198168976600730361738861109104381495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1000843883198168976600730361738861109104381495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036035473802574623549094789899829156357351939199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH4)) = N3.frac (9036035473802574623549094789899829156357351939199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036035473802574623549094789899829156357351939199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036035473802574623549094789899829156357351939199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH4)) = q11EdgeS000G036082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P01AtanDown ^ 2) 3 2 q11EdgeS000G036082P01AtanH4 q11EdgeS000G036082P01AtanH3 q11EdgeS000G036082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bbdaede56fc684ca : q11EdgeS000G036082P01AtanH2 = N3.frac (2731146917620119023893593900825717736389186783331276939019349749704727731) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanH2_exact : hsum (-q11EdgeS000G036082P01AtanDown ^ 2) 2 4 = q11EdgeS000G036082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge8 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (-301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P01AtanH2 = N3.frac (2731146917620119023893593900825717736389186783331276939019349749704727731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbdaede56fc684ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P01AtanH3 = N3.frac (9036035473802574623549094789899829156357351939199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_672ad042d134d04c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-301292530381827172321 : Int) * (9036035473802574623549094789899829156357351939199 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-388927141788847186113884127196868556290473929639227365001968583958697 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH3) = N3.frac (-388927141788847186113884127196868556290473929639227365001968583958697) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-388927141788847186113884127196868556290473929639227365001968583958697 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2731146917620119023893593900825717736389186783331276939019349749704727731 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH3)) = N3.frac (2731146917620119023893593900825717736389186783331276939019349749704727731) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2731146917620119023893593900825717736389186783331276939019349749704727731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2731146917620119023893593900825717736389186783331276939019349749704727731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH3)) = q11EdgeS000G036082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P01AtanDown ^ 2) 2 3 q11EdgeS000G036082P01AtanH3 q11EdgeS000G036082P01AtanH2 q11EdgeS000G036082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_46d67efa824cad65 : q11EdgeS000G036082P01AtanH1 = N3.frac (1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanH1_exact : hsum (-q11EdgeS000G036082P01AtanDown ^ 2) 1 5 = q11EdgeS000G036082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge8 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (-301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P01AtanH1 = N3.frac (1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46d67efa824cad65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P01AtanH2 = N3.frac (2731146917620119023893593900825717736389186783331276939019349749704727731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbdaede56fc684ca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-301292530381827172321 : Int) * (2731146917620119023893593900825717736389186783331276939019349749704727731 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-822874165654293344358136534925099180601147060913222331327882775267318836668024724212924333651 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH2) = N3.frac (-822874165654293344358136534925099180601147060913222331327882775267318836668024724212924333651) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-822874165654293344358136534925099180601147060913222331327882775267318836668024724212924333651 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH2)) = N3.frac (1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH2)) = q11EdgeS000G036082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P01AtanDown ^ 2) 1 4 q11EdgeS000G036082P01AtanH2 q11EdgeS000G036082P01AtanH1 q11EdgeS000G036082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_05e1f663a630d0d5 : q11EdgeS000G036082P01AtanH0 = N3.frac (1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanH0_exact : hsum (-q11EdgeS000G036082P01AtanDown ^ 2) 0 6 = q11EdgeS000G036082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge8 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (-301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P01AtanH0 = N3.frac (1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_05e1f663a630d0d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P01AtanH1 = N3.frac (1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46d67efa824cad65
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-301292530381827172321 : Int) * (1375887520080244783199308197519669037184423252114273133298601278516397738795385454782774358262189 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-414544632445753994973414033662944345798289532468242135184598619917105754728292350631903075822900665662807029401670669 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH1) = N3.frac (-414544632445753994973414033662944345798289532468242135184598619917105754728292350631903075822900665662807029401670669) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-414544632445753994973414033662944345798289532468242135184598619917105754728292350631903075822900665662807029401670669 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH1)) = N3.frac (1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P01AtanDown ^ 2)) * q11EdgeS000G036082P01AtanH1)) = q11EdgeS000G036082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P01AtanDown ^ 2) 0 5 q11EdgeS000G036082P01AtanH1 q11EdgeS000G036082P01AtanH0 q11EdgeS000G036082P01AtanH1_exact hBridge33
theorem q11EdgeS000G036082P01AtanP0_exact : (q11EdgeS000G036082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_78609d7fa9707cfb : q11EdgeS000G036082P01AtanP1 = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanP1_exact : (q11EdgeS000G036082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P01AtanP1 = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78609d7fa9707cfb
  have hBridge2 : q11EdgeS000G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge10 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (301292530381827172321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P01AtanP0 * (q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301292530381827172321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (301292530381827172321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P01AtanP0 * (q11EdgeS000G036082P01AtanDown ^ 2)) = q11EdgeS000G036082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01AtanDown ^ 2) 0 q11EdgeS000G036082P01AtanP0 q11EdgeS000G036082P01AtanP1 q11EdgeS000G036082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2442fd202315c868 : q11EdgeS000G036082P01AtanP2 = N3.frac (90777188863884249688472113782650628527041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanP2_exact : (q11EdgeS000G036082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P01AtanP2 = N3.frac (90777188863884249688472113782650628527041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2442fd202315c868
  have hBridge2 : q11EdgeS000G036082P01AtanP1 = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78609d7fa9707cfb
  have hBridge3 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge10 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301292530381827172321 : Int) * (301292530381827172321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (90777188863884249688472113782650628527041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P01AtanP1 * (q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (90777188863884249688472113782650628527041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90777188863884249688472113782650628527041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (90777188863884249688472113782650628527041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P01AtanP1 * (q11EdgeS000G036082P01AtanDown ^ 2)) = q11EdgeS000G036082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01AtanDown ^ 2) 1 q11EdgeS000G036082P01AtanP1 q11EdgeS000G036082P01AtanP2 q11EdgeS000G036082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_46fe5b170e7536cf : q11EdgeS000G036082P01AtanP3 = N3.frac (27350488933748708550937768615220710331493616982463442315232161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanP3_exact : (q11EdgeS000G036082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P01AtanP3 = N3.frac (27350488933748708550937768615220710331493616982463442315232161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_46fe5b170e7536cf
  have hBridge2 : q11EdgeS000G036082P01AtanP2 = N3.frac (90777188863884249688472113782650628527041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2442fd202315c868
  have hBridge3 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge10 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90777188863884249688472113782650628527041 : Int) * (301292530381827172321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (27350488933748708550937768615220710331493616982463442315232161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P01AtanP2 * (q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (27350488933748708550937768615220710331493616982463442315232161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27350488933748708550937768615220710331493616982463442315232161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (27350488933748708550937768615220710331493616982463442315232161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P01AtanP2 * (q11EdgeS000G036082P01AtanDown ^ 2)) = q11EdgeS000G036082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01AtanDown ^ 2) 2 q11EdgeS000G036082P01AtanP2 q11EdgeS000G036082P01AtanP3 q11EdgeS000G036082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fc376c3fcbabf2a9 : q11EdgeS000G036082P01AtanP4 = N3.frac (8240498018029310634714745871024565907363954246688614492539996149038323541268215681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanP4_exact : (q11EdgeS000G036082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P01AtanP4 = N3.frac (8240498018029310634714745871024565907363954246688614492539996149038323541268215681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc376c3fcbabf2a9
  have hBridge2 : q11EdgeS000G036082P01AtanP3 = N3.frac (27350488933748708550937768615220710331493616982463442315232161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_46fe5b170e7536cf
  have hBridge3 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge10 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27350488933748708550937768615220710331493616982463442315232161 : Int) * (301292530381827172321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8240498018029310634714745871024565907363954246688614492539996149038323541268215681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P01AtanP3 * (q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (8240498018029310634714745871024565907363954246688614492539996149038323541268215681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8240498018029310634714745871024565907363954246688614492539996149038323541268215681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8240498018029310634714745871024565907363954246688614492539996149038323541268215681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P01AtanP3 * (q11EdgeS000G036082P01AtanDown ^ 2)) = q11EdgeS000G036082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01AtanDown ^ 2) 3 q11EdgeS000G036082P01AtanP3 q11EdgeS000G036082P01AtanP4 q11EdgeS000G036082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2b01ad718c46ce6 : q11EdgeS000G036082P01AtanP5 = N3.frac (2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanP5_exact : (q11EdgeS000G036082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P01AtanP5 = N3.frac (2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2b01ad718c46ce6
  have hBridge2 : q11EdgeS000G036082P01AtanP4 = N3.frac (8240498018029310634714745871024565907363954246688614492539996149038323541268215681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc376c3fcbabf2a9
  have hBridge3 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge10 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8240498018029310634714745871024565907363954246688614492539996149038323541268215681 : Int) * (301292530381827172321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P01AtanP4 * (q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P01AtanP4 * (q11EdgeS000G036082P01AtanDown ^ 2)) = q11EdgeS000G036082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01AtanDown ^ 2) 4 q11EdgeS000G036082P01AtanP4 q11EdgeS000G036082P01AtanP5 q11EdgeS000G036082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cdf1096ef4add6a7 : q11EdgeS000G036082P01AtanP6 = N3.frac (748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanP6_exact : (q11EdgeS000G036082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P01AtanP6 = N3.frac (748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cdf1096ef4add6a7
  have hBridge2 : q11EdgeS000G036082P01AtanP5 = N3.frac (2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2b01ad718c46ce6
  have hBridge3 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17357780111 : Int) * (17357780111 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301292530381827172321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P01AtanDown ^ 2) = (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanDown) := pow_two q11EdgeS000G036082P01AtanDown
  have hBridge10 : (q11EdgeS000G036082P01AtanDown ^ 2) = N3.frac (301292530381827172321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2482800499458482672030048168338110310756851573324335063666374915405820645290792472338932873709381365601 : Int) * (301292530381827172321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P01AtanP5 * (q11EdgeS000G036082P01AtanDown ^ 2)) = N3.frac (748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P01AtanP5 * (q11EdgeS000G036082P01AtanDown ^ 2)) = q11EdgeS000G036082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P01AtanDown ^ 2) 5 q11EdgeS000G036082P01AtanP5 q11EdgeS000G036082P01AtanP6 q11EdgeS000G036082P01AtanP5_exact hBridge19
def q11EdgeS000G036082P01AtanSeries : QI := ⟨((85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Rat) / (6435 * 2 ^ 507)), ((85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G036082P01AtanShifted : QI := ⟨((85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Rat) / (6435 * 2 ^ 507)), ((85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G036082P01AtanPositive : QI := ⟨((79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603 : Rat) / (122737884521484375 * 2 ^ 507)), ((79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS000G036082P01AtanValue : QI := ⟨((423101198741 : Rat) / 274877906944), ((846202397483 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e5fddb6a3c4bdc4d : q11EdgeS000G036082P01AtanSeries.lo = N3.frac (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64717f33a501632d : q11EdgeS000G036082P01AtanSeries.hi = N3.frac (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanSeries_exact : atser q11EdgeS000G036082P01AtanRatio = q11EdgeS000G036082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P01AtanRatio q11EdgeS000G036082P01AtanDown q11EdgeS000G036082P01AtanUp q11EdgeS000G036082P01AtanH0 q11EdgeS000G036082P01AtanP6 q11EdgeS000G036082P01AtanSeries
    q11EdgeS000G036082P01AtanDown_exact q11EdgeS000G036082P01AtanUp_exact q11EdgeS000G036082P01AtanH0_exact q11EdgeS000G036082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P01AtanDown = N3.frac (17357780111) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082P01AtanUp = N3.frac (34715560223) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P01AtanH0 = N3.frac (1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_05e1f663a630d0d5
  have hBridge7 : q11EdgeS000G036082P01AtanP6 = N3.frac (748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cdf1096ef4add6a7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17357780111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17357780111 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (17357780111 : Int) * (1247841011669331347450026576338886740999127850555877108305417336426587359966303339818972051878931226835091167703518260211 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (21659749894044038571436901873196551468796269672724983964703965955780013888427097742102627422568972629094974947635894801815818463421 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanH0) = N3.frac (21659749894044038571436901873196551468796269672724983964703965955780013888427097742102627422568972629094974947635894801815818463421) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17357780111 : Int) * (748049244915110568362492379058864879808984087178232647518884025368439119823945526871818937510477344663863949687639328729921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (12984474305436074106888376055617037708984789467537816761234158632455912001194427487883074799912515507322509646298010602769613624401231 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanP6) = N3.frac (12984474305436074106888376055617037708984789467537816761234158632455912001194427487883074799912515507322509646298010602769613624401231) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12984474305436074106888376055617037708984789467537816761234158632455912001194427487883074799912515507322509646298010602769613624401231 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (12984474305436074106888376055617037708984789467537816761234158632455912001194427487883074799912515507322509646298010602769613624401231 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanP6) / (13 : Rat)) = N3.frac (12984474305436074106888376055617037708984789467537816761234158632455912001194427487883074799912515507322509646298010602769613624401231) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((21659749894044038571436901873196551468796269672724983964703965955780013888427097742102627422568972629094974947635894801815818463421 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (12984474305436074106888376055617037708984789467537816761234158632455912001194427487883074799912515507322509646298010602769613624401231 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanH0) - ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanP6) / (13 : Rat))) = N3.frac (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((21659749894044038571436901873196551468796269672724983964703965955780013888427097742102627422568972629094974947635894801815818463421 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (12984474305436074106888376055617037708984789467537816761234158632455912001194427487883074799912515507322509646298010602769613624401231 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (85101350403241466956148670329669625277588684791717005853230066183594816872077675297384695346343683691301846222741404260199221085910012152556537800384670657 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanH0) + ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanP6) / (13 : Rat))) = N3.frac (85101350403241466956148670329669625277588684791717005853230066183594816872077675297384695346343683691301846222741404260199221085910012152556537800384670657) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34715560223 : Int) * 549755813888 - (17357780111 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G036082P01AtanUp - q11EdgeS000G036082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((85101350403241466956148670329669625277588684791717005853230066183594816872077675297384695346343683691301846222741404260199221085910012152556537800384670657 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanH0) + ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P01AtanUp - q11EdgeS000G036082P01AtanDown)) = N3.frac (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P01AtanSeries.lo = N3.frac (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5fddb6a3c4bdc4d
  have hBridge52 : q11EdgeS000G036082P01AtanSeries.hi = N3.frac (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64717f33a501632d
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanH0) - ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanP6) / (13 : Rat))) = q11EdgeS000G036082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanH0) + ((q11EdgeS000G036082P01AtanDown * q11EdgeS000G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P01AtanUp - q11EdgeS000G036082P01AtanDown)) = q11EdgeS000G036082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d08991aecb129fce : q11EdgeS000G036082P01AtanShifted.lo = N3.frac (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cc1683435c730e2 : q11EdgeS000G036082P01AtanShifted.hi = N3.frac (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanShifted_exact : atanS q11EdgeS000G036082P01AtanReduced = q11EdgeS000G036082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P01AtanReduced q11EdgeS000G036082P01AtanRatio q11EdgeS000G036082P01AtanIndex q11EdgeS000G036082P01AtanSeries q11EdgeS000G036082P01AtanShifted
    q11EdgeS000G036082P01AtanIndex_exact q11EdgeS000G036082P01AtanRatio_exact q11EdgeS000G036082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P01AtanSeries.lo = N3.frac (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5fddb6a3c4bdc4d
  have hBridge5 : q11EdgeS000G036082P01AtanSeries.hi = N3.frac (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64717f33a501632d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P01AtanSeries.lo) = N3.frac (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P01AtanSeries.hi) = N3.frac (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P01AtanShifted.lo = N3.frac (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d08991aecb129fce
  have hBridge17 : q11EdgeS000G036082P01AtanShifted.hi = N3.frac (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1cc1683435c730e2
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P01AtanSeries.lo) = q11EdgeS000G036082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P01AtanSeries.hi) = q11EdgeS000G036082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7d9afdbed765195e : q11EdgeS000G036082P01AtanPositive.lo = N3.frac (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9c2a4c15d44a336 : q11EdgeS000G036082P01AtanPositive.hi = N3.frac (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P01AtanPositive_exact : atanP q11EdgeS000G036082P01AtanMagnitude = q11EdgeS000G036082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P01AtanMagnitude q11EdgeS000G036082P01AtanReduced q11EdgeS000G036082P01AtanShifted q11EdgeS000G036082P01AtanPositive
    q11EdgeS000G036082P01AtanReduced_exact q11EdgeS000G036082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P01AtanMagnitude = N3.frac (203098817069820076663) (6412564485000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6412564485000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6412564484999999999 rfl
  have hInt7 : (1 : Int) * 6412564485000000000 < (203098817069820076663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196686252584820076662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P01AtanShifted.lo = N3.frac (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d08991aecb129fce
  have hBridge24 : q11EdgeS000G036082P01AtanShifted.hi = N3.frac (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1cc1683435c730e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (85101350405693670559820961590526629449185245482328850219446996036595143414459177633725661138027542306196080943739144287270296722913455478178634982506982337 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P01AtanShifted.hi) = N3.frac (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (85101350403241466943294040767287911911769192496656138521335124610732378278455858251253342465161200478297602170828013907949936536074981655814620312227451967 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P01AtanShifted.lo) = N3.frac (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P01AtanPositive.lo = N3.frac (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d9afdbed765195e
  have hBridge46 : q11EdgeS000G036082P01AtanPositive.hi = N3.frac (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9c2a4c15d44a336
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P01AtanShifted.hi) = q11EdgeS000G036082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P01AtanShifted.lo) = q11EdgeS000G036082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P01AtanValue_exact : atanI q11EdgeS000G036082P01AtanArgument = q11EdgeS000G036082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P01AtanArgument q11EdgeS000G036082P01AtanMagnitude q11EdgeS000G036082P01AtanPositive q11EdgeS000G036082P01AtanValue
    q11EdgeS000G036082P01AtanMagnitude_exact q11EdgeS000G036082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P01AtanArgument = N3.frac (203098817069820076663) (6412564485000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6412564485000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6412564484999999999 rfl
  have hInt7 : (0 : Int) * 6412564485000000000 ≤ (203098817069820076663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203098817069820076663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P01AtanPositive.lo = N3.frac (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d9afdbed765195e
  have hBridge10 : q11EdgeS000G036082P01AtanPositive.hi = N3.frac (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9c2a4c15d44a336
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1692404794964 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25999636640991093471377858772283771504736844448460898214988866523592722926722671520563681621394860316350414623197195546604965266054902888115269622557415106028751896444928 rfl
  have hInt13 : (79157278768238559113765861272904596652236331622141603858294439059352286075742459629339316191236395192172387724388879914513182827344793302737215268966343068108315324121603 : Int) * 1099511627776 < ((1692404794964 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25426800277494436151510021352436932949643261914544770535804541566491800949898619399050192998031881019748110309324408596325486506095420608706432220796184893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P01AtanPositive.lo) = N3.frac (1692404794964) 1099511627776 := root129_rdn_cert (1692404794964 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1692404794966 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25999637193292041266276238759649173069819823176666726710206844719006114649104671560388818823193120776934463055385082757508051686488792283134474783043263887170034410192895 rfl
  have hInt17 : (79157278768285331186176598362115072349083834777527336433646171123185265719850493888235942398587685962030361554061619593089281687260515524470468271507658237876664555994621 : Int) * 1099511627776 ≤ (1692404794966 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25426799725193488356611641365071531384560283186338942040586563371078409227516619359225055796233620559164061877136521385422400085661531213687227060310336112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS000G036082P01AtanPositive.hi) = N3.frac (1692404794966) 1099511627776 := root129_rup_cert (1692404794966 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P01AtanValue.lo = N3.frac (423101198741) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G036082P01AtanValue.hi = N3.frac (846202397483) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692404794964 : Int) * 274877906944 = (423101198741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P01AtanPositive.lo) = q11EdgeS000G036082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692404794966 : Int) * 549755813888 = (846202397483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P01AtanPositive.hi) = q11EdgeS000G036082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P01 : EV := ⟨⟨((-542582908657 : Rat) / 1099511627776), ((-271291454327 : Rat) / 549755813888)⟩, ⟨((389357312611 : Rat) / 549755813888), ((778714625223 : Rat) / 1099511627776)⟩, ⟨((423101198741 : Rat) / 274877906944), ((846202397483 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G036082P01AtU_exact : edge q11EdgeS000G036082P01U q11EdgeS000G036082Y = q11EdgeS000G036082P01 := by
  refine q11Edge082_exact q11EdgeS000G036082P01U q11EdgeS000G036082Y q11EdgeS000G036082P01LogArgument q11EdgeS000G036082P01AtanArgument q11EdgeS000G036082P01LogValue q11EdgeS000G036082P01AtanValue q11EdgeS000G036082P01
    q11EdgeS000G036082P01LogArgument_exact q11EdgeS000G036082P01AtanArgument_exact q11EdgeS000G036082P01LogValue_exact q11EdgeS000G036082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P01U = N3.frac (203098817069820076663) (100078413804607622500) := rfl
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
  have hInt18 : (0 : Int) * 100078413804607622500 ≤ (203098817069820076663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203098817069820076663 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P01LogValue.lo = N3.frac (389357312611) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G036082P01LogValue.hi = N3.frac (778714625223) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389357312611 : Int) * (549755813888 : Int) = (389357312611 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.lo) = N3.frac (389357312611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778714625223 : Int) * (1099511627776 : Int) = (778714625223 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.hi) = N3.frac (778714625223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P01AtanValue.lo = N3.frac (423101198741) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G036082P01AtanValue.hi = N3.frac (846202397483) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389357312611 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160398501277 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160398501277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55018689833772118111976161280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203098817069820076663 : Int) * (-160398501277 : Int) * (55018689833772118111976161280000 : Int) = (-32576745869130724964790443398651 : Int) * 100078413804607622500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.lo) - (1 : Rat))) = N3.frac (-32576745869130724964790443398651) (55018689833772118111976161280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85966702865268934549962752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (423101198741 : Int) * (85966702865268934549962752 : Int) = (8478636626898322854328125 : Int) * 40031365521843049 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P01AtanValue.lo) = N3.frac (8478636626898322854328125) (85966702865268934549962752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55018689833772118111976161280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85966702865268934549962752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55018689833772118111976161280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32576745869130724964790443398651 : Int) * 85966702865268934549962752 + (8478636626898322854328125 : Int) * 55018689833772118111976161280000) * (55018689833772118111976161280000 : Int) = (-27150418427915798338020443398651 : Int) * 55018689833772118111976161280000 * 85966702865268934549962752 := rfl
  have hBridge57 : ((q11EdgeS000G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P01AtanValue.lo)) = N3.frac (-27150418427915798338020443398651) (55018689833772118111976161280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778714625223 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320797002553 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320797002553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100078413804607622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (203098817069820076663 : Int) * (-320797002553 : Int) * (110037379667544236223952322560000 : Int) = (-65153491738058351112511066720639 : Int) * 100078413804607622500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.hi) - (1 : Rat))) = N3.frac (-65153491738058351112511066720639) (110037379667544236223952322560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (846202397483 : Int) * (171933405730537869099925504 : Int) = (16957273253816684972671875 : Int) * 40031365521843049 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P01AtanValue.hi) = N3.frac (16957273253816684972671875) (171933405730537869099925504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65153491738058351112511066720639 : Int) * 171933405730537869099925504 + (16957273253816684972671875 : Int) * 110037379667544236223952322560000) * (110037379667544236223952322560000 : Int) = (-54300836855615672730001066720639 : Int) * 110037379667544236223952322560000 * 171933405730537869099925504 := rfl
  have hBridge77 : ((q11EdgeS000G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P01AtanValue.hi)) = N3.frac (-54300836855615672730001066720639) (110037379667544236223952322560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55018689833772118111976161280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-542582908657 : Int) * 55018689833772118111976161280000 ≤ (-27150418427915798338020443398651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28185325600363622731705508429824 rfl
  have hInt80 : (-27150418427915798338020443398651 : Int) * 1099511627776 < ((-542582908657 : Int)+1) * 55018689833772118111976161280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26833364233408495380270652850175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P01AtanValue.lo))) = N3.frac (-542582908657) 1099511627776 := root129_rdn_cert (-542582908657 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110037379667544236223952322560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-542582908654 : Int)-1) * 110037379667544236223952322560000 < (-54300836855615672730001066720639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73706781251698534421406611931135 rfl
  have hInt84 : (-54300836855615672730001066720639 : Int) * 1099511627776 ≤ (-542582908654 : Int) * 110037379667544236223952322560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36330598415845701802545710628864 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P01AtanValue.hi))) = N3.frac (-542582908654) 1099511627776 := root129_rup_cert (-542582908654 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P01.g.lo = N3.frac (-542582908657) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-542582908657 : Int) * 1099511627776 = (-542582908657 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P01AtanValue.lo))) = q11EdgeS000G036082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P01.g.hi = N3.frac (-271291454327) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-542582908654 : Int) * 549755813888 = (-271291454327 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P01AtanValue.hi))) = q11EdgeS000G036082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P01.l.lo = N3.frac (389357312611) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389357312611 : Int) * 549755813888 = (389357312611 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.lo) = q11EdgeS000G036082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P01.l.hi = N3.frac (778714625223) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778714625223 : Int) * 1099511627776 = (778714625223 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P01LogValue.hi) = q11EdgeS000G036082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P01.a.lo = N3.frac (423101198741) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423101198741 : Int) * 274877906944 = (423101198741 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G036082P01AtanValue.lo = q11EdgeS000G036082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P01.a.hi = N3.frac (846202397483) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846202397483 : Int) * 549755813888 = (846202397483 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G036082P01AtanValue.hi = q11EdgeS000G036082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P01_exact : edge (q11EdgeS000G036082X - pinnedEdge 1) q11EdgeS000G036082Y = q11EdgeS000G036082P01 := by
  rw [q11EdgeS000G036082P01U_exact]
  exact q11EdgeS000G036082P01AtU_exact

end Li2Lean.P0.Q11Data
end
