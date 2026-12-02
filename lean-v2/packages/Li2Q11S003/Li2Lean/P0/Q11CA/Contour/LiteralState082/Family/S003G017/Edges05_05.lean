/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082P05U : Rat := ((3786499362551918651117 : Rat) / 2540968237854156602500)
def q11EdgeS003G017082P05LogArgument : Rat := ((14874681262933542882891081372158808765347689 : Rat) / 6456519585783657762482253086594343006250000)
def q11EdgeS003G017082P05AtanArgument : Rat := ((3786499362551918651117 : Rat) / 732873686475000000000)
theorem q11EdgeS003G017082P05U_exact : q11EdgeS003G017082X - pinnedEdge 5 = q11EdgeS003G017082P05U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (28 : Int) * 5081936475708313205000) * (2540968237854156602500 : Int) = (3786499362551918651117 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 5) = N3.frac (3786499362551918651117) (2540968237854156602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P05U = N3.frac (3786499362551918651117) (2540968237854156602500) := rfl
  have hInt9 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3786499362551918651117 : Int) * 2540968237854156602500 = (3786499362551918651117 : Int) * 2540968237854156602500 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 5) = q11EdgeS003G017082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P05LogArgument_exact : q11EdgeS003G017082P05U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P05LogArgument := by
  have hBridge1 : q11EdgeS003G017082P05U = N3.frac (3786499362551918651117) (2540968237854156602500) := rfl
  have hInt2 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3786499362551918651117 : Int) * (3786499362551918651117 : Int) * (6456519585783657762482253086594343006250000 : Int) = (14337577422606086284965456372158808765347689 : Int) * 2540968237854156602500 * 2540968237854156602500 := rfl
  have hBridge6 : (q11EdgeS003G017082P05U * q11EdgeS003G017082P05U) = N3.frac (14337577422606086284965456372158808765347689) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05U ^ 2) = (q11EdgeS003G017082P05U * q11EdgeS003G017082P05U) := pow_two q11EdgeS003G017082P05U
  have hBridge8 : (q11EdgeS003G017082P05U ^ 2) = N3.frac (14337577422606086284965456372158808765347689) (6456519585783657762482253086594343006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14337577422606086284965456372158808765347689 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 6456519585783657762482253086594343006250000) * (6456519585783657762482253086594343006250000 : Int) = (14874681262933542882891081372158808765347689 : Int) * 6456519585783657762482253086594343006250000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P05U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (14874681262933542882891081372158808765347689) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P05LogArgument = N3.frac (14874681262933542882891081372158808765347689) (6456519585783657762482253086594343006250000) := rfl
  have hInt23 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14874681262933542882891081372158808765347689 : Int) * 6456519585783657762482253086594343006250000 = (14874681262933542882891081372158808765347689 : Int) * 6456519585783657762482253086594343006250000 := rfl
  have hBridge26 : ((q11EdgeS003G017082P05U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P05AtanArgument_exact : q11EdgeS003G017082P05U / q11EdgeS003G017082Y = q11EdgeS003G017082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P05U = N3.frac (3786499362551918651117) (2540968237854156602500) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (732873686475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3786499362551918651117 : Int) * 1016387295141662641 * (732873686475000000000 : Int) = (3786499362551918651117 : Int) * 2540968237854156602500 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P05U / q11EdgeS003G017082Y) = N3.frac (3786499362551918651117) (732873686475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P05AtanArgument = N3.frac (3786499362551918651117) (732873686475000000000) := rfl
  have hInt10 : (732873686475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (732873686475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3786499362551918651117 : Int) * 732873686475000000000 = (3786499362551918651117 : Int) * 732873686475000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P05U / q11EdgeS003G017082Y) = q11EdgeS003G017082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P05LogK : Int := 1
def q11EdgeS003G017082P05LogDown : Rat := ((1266540338859 : Rat) / 1099511627776)
def q11EdgeS003G017082P05LogUp : Rat := ((316635084715 : Rat) / 274877906944)
def q11EdgeS003G017082P05LogY : Rat := ((167028711083 : Rat) / 2366051966635)
theorem q11EdgeS003G017082P05LogK_exact : logRed q11EdgeS003G017082P05LogArgument = q11EdgeS003G017082P05LogK := by
  have hBridge1 : q11EdgeS003G017082P05LogArgument = N3.frac (14874681262933542882891081372158808765347689) (6456519585783657762482253086594343006250000) := rfl
  have hInt2 : (6456519585783657762482253086594343006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1504365835311822117581004550413052357652791 : Int) * 14874681262933542882891081372158808765347689 + (3465793297116457608923198763290539501876169 : Int) * 6456519585783657762482253086594343006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P05LogArgument.num = (14874681262933542882891081372158808765347689 : Int) ∧ q11EdgeS003G017082P05LogArgument.den = (6456519585783657762482253086594343006250000 : Nat) := N3.canonical hInt2 (-1504365835311822117581004550413052357652791) (3465793297116457608923198763290539501876169) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14874681262933542882891081372158808765347689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14874681262933542882891081372158808765347689 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14874681262933542882891081372158808765347689 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6456519585783657762482253086594343006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6456519585783657762482253086594343006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6456519585783657762482253086594343006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12913039171567315524964506173188686012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14874681262933542882891081372158808765347689 : Int) * 1 * (12913039171567315524964506173188686012500000 : Int) = (14874681262933542882891081372158808765347689 : Int) * 6456519585783657762482253086594343006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P05LogArgument / pow2z (1 : Int)) = N3.frac (14874681262933542882891081372158808765347689) (12913039171567315524964506173188686012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12913039171567315524964506173188686012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12913039171567315524964506173188686012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14874681262933542882891081372158808765347689 : Int) * 3 ≤ (4 : Int) * 12913039171567315524964506173188686012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7028112897468633451184780576278317753956933 rfl
  have hBridge42 : (q11EdgeS003G017082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12913039171567315524964506173188686012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12913039171567315524964506173188686012499999 rfl
  have hInt45 : (2 : Int) * 12913039171567315524964506173188686012500000 ≤ (14874681262933542882891081372158808765347689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18797965445665997598744231770099054271043067 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14874681262933542882891081372158808765347689 : Int) - (Nat.log2 6456519585783657762482253086594343006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G017082P05LogDown_exact : rdn (q11EdgeS003G017082P05LogArgument / pow2z q11EdgeS003G017082P05LogK) = q11EdgeS003G017082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogArgument = N3.frac (14874681262933542882891081372158808765347689) (6456519585783657762482253086594343006250000) := rfl
  have hInt10 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12913039171567315524964506173188686012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14874681262933542882891081372158808765347689 : Int) * 1 * (12913039171567315524964506173188686012500000 : Int) = (14874681262933542882891081372158808765347689 : Int) * 6456519585783657762482253086594343006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P05LogArgument / pow2z q11EdgeS003G017082P05LogK) = N3.frac (14874681262933542882891081372158808765347689) (12913039171567315524964506173188686012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12913039171567315524964506173188686012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1266540338859 : Int) * 12913039171567315524964506173188686012500000 ≤ (14874681262933542882891081372158808765347689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818744960755497877207749947830845252309664 rfl
  have hInt18 : (14874681262933542882891081372158808765347689 : Int) * 1099511627776 < ((1266540338859 : Int)+1) * 12913039171567315524964506173188686012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12094294210811817647756756225357840760190335 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P05LogArgument / pow2z q11EdgeS003G017082P05LogK)) = N3.frac (1266540338859) 1099511627776 := root129_rdn_cert (1266540338859 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P05LogDown = N3.frac (1266540338859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266540338859 : Int) * 1099511627776 = (1266540338859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P05LogArgument / pow2z q11EdgeS003G017082P05LogK)) = q11EdgeS003G017082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P05LogUp_exact : rup (q11EdgeS003G017082P05LogArgument / pow2z q11EdgeS003G017082P05LogK) = q11EdgeS003G017082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogArgument = N3.frac (14874681262933542882891081372158808765347689) (6456519585783657762482253086594343006250000) := rfl
  have hInt10 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12913039171567315524964506173188686012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14874681262933542882891081372158808765347689 : Int) * 1 * (12913039171567315524964506173188686012500000 : Int) = (14874681262933542882891081372158808765347689 : Int) * 6456519585783657762482253086594343006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P05LogArgument / pow2z q11EdgeS003G017082P05LogK) = N3.frac (14874681262933542882891081372158808765347689) (12913039171567315524964506173188686012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12913039171567315524964506173188686012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1266540338860 : Int)-1) * 12913039171567315524964506173188686012500000 < (14874681262933542882891081372158808765347689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818744960755497877207749947830845252309663 rfl
  have hInt18 : (14874681262933542882891081372158808765347689 : Int) * 1099511627776 ≤ (1266540338860 : Int) * 12913039171567315524964506173188686012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12094294210811817647756756225357840760190336 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P05LogArgument / pow2z q11EdgeS003G017082P05LogK)) = N3.frac (1266540338860) 1099511627776 := root129_rup_cert (1266540338860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P05LogUp = N3.frac (316635084715) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266540338860 : Int) * 274877906944 = (316635084715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P05LogArgument / pow2z q11EdgeS003G017082P05LogK)) = q11EdgeS003G017082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P05LogY_exact : logCoordinate q11EdgeS003G017082P05LogDown = q11EdgeS003G017082P05LogY := by
  have hBridge1 : q11EdgeS003G017082P05LogDown = N3.frac (1266540338859) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1266540338859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (167028711083 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P05LogDown - (1 : Rat)) = N3.frac (167028711083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1266540338859 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2366051966635 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P05LogDown + (1 : Rat)) = N3.frac (2366051966635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167028711083 : Int) * 1099511627776 * (2366051966635 : Int) = (167028711083 : Int) * 1099511627776 * (2366051966635 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P05LogDown - (1 : Rat)) / (q11EdgeS003G017082P05LogDown + (1 : Rat))) = N3.frac (167028711083) (2366051966635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P05LogDown = ((q11EdgeS003G017082P05LogDown - (1 : Rat)) / (q11EdgeS003G017082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P05LogDown = N3.frac (167028711083) (2366051966635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt23 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167028711083 : Int) * 2366051966635 = (167028711083 : Int) * 2366051966635 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P05LogDown = q11EdgeS003G017082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P05LogH0 : Rat := ((545256663256724253650172929785860365626271988742363697111495110471631708329490174944385539815062138137074558544667746626080516 : Rat) / 544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875)
def q11EdgeS003G017082P05LogH1 : Rat := ((32509436558832021043929662058993648757105417293393540311995546442925280204544964428733010853003428769 : Rat) / 97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875)
def q11EdgeS003G017082P05LogH2 : Rat := ((3486262183159838464481119640062337951639214979012997704070811550152817227296 : Rat) / 17369242099341548064617965460625130853845046536616490823391416991803122046875)
def q11EdgeS003G017082P05LogH3 : Rat := ((444960234422253215176758226805507834380302330817289 : Rat) / 3102646596576737169527229419752691647299361260661875)
def q11EdgeS003G017082P05LogH4 : Rat := ((61831308309925297268751476 : Rat) / 554221988972917764169099275)
def q11EdgeS003G017082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P05LogP1 : Rat := ((27898590326048287032889 : Rat) / 5598201908817351153223225)
def q11EdgeS003G017082P05LogP2 : Rat := ((778331342180675066573258930101173223367686321 : Rat) / 31339864611886234035628579997501935831306679400625)
def q11EdgeS003G017082P05LogP3 : Rat := ((21714347253421960467568545327533546709181679039587372258721962411369 : Rat) / 175446889892338869339575408693183139937828752895116068923145626179829515625)
def q11EdgeS003G017082P05LogP4 : Rat := ((605799678220771098096451408439512247827337625877466308183002107030800809432358396650515041 : Rat) / 982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625)
def q11EdgeS003G017082P05LogP5 : Rat := ((16900957042333169718600448269436375147847785107718845777599289613954338078635516092979997837079992093223556183449 : Rat) / 5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625)
def q11EdgeS003G017082P05LogP6 : Rat := ((471512876642193838248821326280458775892889454706988926975879713042166826603406285787776382402886005437741425136817098525833741180454161 : Rat) / 30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625)
theorem q11EdgeS003G017082P05LogH6_exact : hsum (q11EdgeS003G017082P05LogY ^ 2) 6 0 = q11EdgeS003G017082P05LogH6 := by
  have hBridge1 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt2 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge6 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge8 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P05LogH5_exact : hsum (q11EdgeS003G017082P05LogY ^ 2) 5 1 = q11EdgeS003G017082P05LogH5 := by
  have hBridge1 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt2 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge6 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge8 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27898590326048287032889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5598201908817351153223225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH6)) = q11EdgeS003G017082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 5 0 q11EdgeS003G017082P05LogH6 q11EdgeS003G017082P05LogH5 q11EdgeS003G017082P05LogH6_exact hBridge32
theorem q11EdgeS003G017082P05LogH4_exact : hsum (q11EdgeS003G017082P05LogY ^ 2) 4 2 = q11EdgeS003G017082P05LogH4 := by
  have hBridge1 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt2 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge6 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge8 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogH4 = N3.frac (61831308309925297268751476) (554221988972917764169099275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61580220996990862685455475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27898590326048287032889 : Int) * (1 : Int) * (61580220996990862685455475 : Int) = (27898590326048287032889 : Int) * 5598201908817351153223225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH5) = N3.frac (27898590326048287032889) (61580220996990862685455475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61580220996990862685455475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (554221988972917764169099275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61580220996990862685455475 + (27898590326048287032889 : Int) * 9) * (554221988972917764169099275 : Int) = (61831308309925297268751476 : Int) * 9 * 61580220996990862685455475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH5)) = N3.frac (61831308309925297268751476) (554221988972917764169099275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (554221988972917764169099275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554221988972917764169099275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61831308309925297268751476 : Int) * 554221988972917764169099275 = (61831308309925297268751476 : Int) * 554221988972917764169099275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH5)) = q11EdgeS003G017082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 4 1 q11EdgeS003G017082P05LogH5 q11EdgeS003G017082P05LogH4 q11EdgeS003G017082P05LogH5_exact hBridge32
theorem q11EdgeS003G017082P05LogH3_exact : hsum (q11EdgeS003G017082P05LogY ^ 2) 3 3 = q11EdgeS003G017082P05LogH3 := by
  have hBridge1 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt2 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge6 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge8 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogH3 = N3.frac (444960234422253215176758226805507834380302330817289) (3102646596576737169527229419752691647299361260661875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P05LogH4 = N3.frac (61831308309925297268751476) (554221988972917764169099275) := rfl
  have hInt19 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (554221988972917764169099275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3102646596576737169527229419752691647299361260661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27898590326048287032889 : Int) * (61831308309925297268751476 : Int) * (3102646596576737169527229419752691647299361260661875 : Int) = (1725006339862190958582595412266170480393579294164 : Int) * 5598201908817351153223225 * 554221988972917764169099275 := rfl
  have hBridge23 : ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH4) = N3.frac (1725006339862190958582595412266170480393579294164) (3102646596576737169527229419752691647299361260661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3102646596576737169527229419752691647299361260661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3102646596576737169527229419752691647299361260661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3102646596576737169527229419752691647299361260661875 + (1725006339862190958582595412266170480393579294164 : Int) * 7) * (3102646596576737169527229419752691647299361260661875 : Int) = (444960234422253215176758226805507834380302330817289 : Int) * 7 * 3102646596576737169527229419752691647299361260661875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH4)) = N3.frac (444960234422253215176758226805507834380302330817289) (3102646596576737169527229419752691647299361260661875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3102646596576737169527229419752691647299361260661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3102646596576737169527229419752691647299361260661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (444960234422253215176758226805507834380302330817289 : Int) * 3102646596576737169527229419752691647299361260661875 = (444960234422253215176758226805507834380302330817289 : Int) * 3102646596576737169527229419752691647299361260661875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH4)) = q11EdgeS003G017082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 3 2 q11EdgeS003G017082P05LogH4 q11EdgeS003G017082P05LogH3 q11EdgeS003G017082P05LogH4_exact hBridge32
theorem q11EdgeS003G017082P05LogH2_exact : hsum (q11EdgeS003G017082P05LogY ^ 2) 2 4 = q11EdgeS003G017082P05LogH2 := by
  have hBridge1 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt2 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge6 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge8 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogH2 = N3.frac (3486262183159838464481119640062337951639214979012997704070811550152817227296) (17369242099341548064617965460625130853845046536616490823391416991803122046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P05LogH3 = N3.frac (444960234422253215176758226805507834380302330817289) (3102646596576737169527229419752691647299361260661875) := rfl
  have hInt19 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3102646596576737169527229419752691647299361260661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17369242099341548064617965460625130853845046536616490823391416991803122046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27898590326048287032889 : Int) * (444960234422253215176758226805507834380302330817289 : Int) * (17369242099341548064617965460625130853845046536616490823391416991803122046875 : Int) = (12413763291528851557526547937311780870205671689699539392528151792192817921 : Int) * 5598201908817351153223225 * 3102646596576737169527229419752691647299361260661875 := rfl
  have hBridge23 : ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH3) = N3.frac (12413763291528851557526547937311780870205671689699539392528151792192817921) (17369242099341548064617965460625130853845046536616490823391416991803122046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17369242099341548064617965460625130853845046536616490823391416991803122046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17369242099341548064617965460625130853845046536616490823391416991803122046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17369242099341548064617965460625130853845046536616490823391416991803122046875 + (12413763291528851557526547937311780870205671689699539392528151792192817921 : Int) * 5) * (17369242099341548064617965460625130853845046536616490823391416991803122046875 : Int) = (3486262183159838464481119640062337951639214979012997704070811550152817227296 : Int) * 5 * 17369242099341548064617965460625130853845046536616490823391416991803122046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH3)) = N3.frac (3486262183159838464481119640062337951639214979012997704070811550152817227296) (17369242099341548064617965460625130853845046536616490823391416991803122046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17369242099341548064617965460625130853845046536616490823391416991803122046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17369242099341548064617965460625130853845046536616490823391416991803122046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3486262183159838464481119640062337951639214979012997704070811550152817227296 : Int) * 17369242099341548064617965460625130853845046536616490823391416991803122046875 = (3486262183159838464481119640062337951639214979012997704070811550152817227296 : Int) * 17369242099341548064617965460625130853845046536616490823391416991803122046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH3)) = q11EdgeS003G017082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 2 3 q11EdgeS003G017082P05LogH3 q11EdgeS003G017082P05LogH2 q11EdgeS003G017082P05LogH3_exact hBridge32
theorem q11EdgeS003G017082P05LogH1_exact : hsum (q11EdgeS003G017082P05LogY ^ 2) 1 5 = q11EdgeS003G017082P05LogH1 := by
  have hBridge1 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt2 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge6 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge8 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogH1 = N3.frac (32509436558832021043929662058993648757105417293393540311995546442925280204544964428733010853003428769) (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P05LogH2 = N3.frac (3486262183159838464481119640062337951639214979012997704070811550152817227296) (17369242099341548064617965460625130853845046536616490823391416991803122046875) := rfl
  have hInt19 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17369242099341548064617965460625130853845046536616490823391416991803122046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27898590326048287032889 : Int) * (3486262183159838464481119640062337951639214979012997704070811550152817227296 : Int) * (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 : Int) = (97261800417171050753593575061770070696923692810407346440203895996957399285593478896926447740538144 : Int) * 5598201908817351153223225 * 17369242099341548064617965460625130853845046536616490823391416991803122046875 := rfl
  have hBridge23 : ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH2) = N3.frac (97261800417171050753593575061770070696923692810407346440203895996957399285593478896926447740538144) (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 + (97261800417171050753593575061770070696923692810407346440203895996957399285593478896926447740538144 : Int) * 3) * (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 : Int) = (32509436558832021043929662058993648757105417293393540311995546442925280204544964428733010853003428769 : Int) * 3 * 97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH2)) = N3.frac (32509436558832021043929662058993648757105417293393540311995546442925280204544964428733010853003428769) (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32509436558832021043929662058993648757105417293393540311995546442925280204544964428733010853003428769 : Int) * 97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 = (32509436558832021043929662058993648757105417293393540311995546442925280204544964428733010853003428769 : Int) * 97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH2)) = q11EdgeS003G017082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 1 4 q11EdgeS003G017082P05LogH2 q11EdgeS003G017082P05LogH1 q11EdgeS003G017082P05LogH2_exact hBridge32
theorem q11EdgeS003G017082P05LogH0_exact : hsum (q11EdgeS003G017082P05LogY ^ 2) 0 6 = q11EdgeS003G017082P05LogH0 := by
  have hBridge1 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt2 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge6 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge8 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P05LogH0 = N3.frac (545256663256724253650172929785860365626271988742363697111495110471631708329490174944385539815062138137074558544667746626080516) (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P05LogH1 = N3.frac (32509436558832021043929662058993648757105417293393540311995546442925280204544964428733010853003428769) (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875) := rfl
  have hInt19 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27898590326048287032889 : Int) * (32509436558832021043929662058993648757105417293393540311995546442925280204544964428733010853003428769 : Int) * (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 : Int) = (906967452285511536387523671727064022216068400439438590716416136991144409727668505810071296365104031891312459203398471783641 : Int) * 5598201908817351153223225 * 97236524275244549979528205451795636059225480801749398896666027640784968415778112849508253215788671875 := rfl
  have hBridge23 : ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH1) = N3.frac (906967452285511536387523671727064022216068400439438590716416136991144409727668505810071296365104031891312459203398471783641) (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 + (906967452285511536387523671727064022216068400439438590716416136991144409727668505810071296365104031891312459203398471783641 : Int) * 1) * (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 : Int) = (545256663256724253650172929785860365626271988742363697111495110471631708329490174944385539815062138137074558544667746626080516 : Int) * 1 * 544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH1)) = N3.frac (545256663256724253650172929785860365626271988742363697111495110471631708329490174944385539815062138137074558544667746626080516) (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (545256663256724253650172929785860365626271988742363697111495110471631708329490174944385539815062138137074558544667746626080516 : Int) * 544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 = (545256663256724253650172929785860365626271988742363697111495110471631708329490174944385539815062138137074558544667746626080516 : Int) * 544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P05LogY ^ 2) * q11EdgeS003G017082P05LogH1)) = q11EdgeS003G017082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 0 5 q11EdgeS003G017082P05LogH1 q11EdgeS003G017082P05LogH0 q11EdgeS003G017082P05LogH1_exact hBridge32
theorem q11EdgeS003G017082P05LogP0_exact : (q11EdgeS003G017082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P05LogP0 := by
  have hBridge1 : q11EdgeS003G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P05LogP1_exact : (q11EdgeS003G017082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P05LogP1 := by
  have hBridge1 : q11EdgeS003G017082P05LogP1 = N3.frac (27898590326048287032889) (5598201908817351153223225) := rfl
  have hBridge2 : q11EdgeS003G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt4 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge8 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge10 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27898590326048287032889 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 1 * 5598201908817351153223225 := rfl
  have hBridge15 : (q11EdgeS003G017082P05LogP0 * (q11EdgeS003G017082P05LogY ^ 2)) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27898590326048287032889 : Int) * 5598201908817351153223225 = (27898590326048287032889 : Int) * 5598201908817351153223225 := rfl
  have hBridge19 : (q11EdgeS003G017082P05LogP0 * (q11EdgeS003G017082P05LogY ^ 2)) = q11EdgeS003G017082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 0 q11EdgeS003G017082P05LogP0 q11EdgeS003G017082P05LogP1 q11EdgeS003G017082P05LogP0_exact hBridge19
theorem q11EdgeS003G017082P05LogP2_exact : (q11EdgeS003G017082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P05LogP2 := by
  have hBridge1 : q11EdgeS003G017082P05LogP2 = N3.frac (778331342180675066573258930101173223367686321) (31339864611886234035628579997501935831306679400625) := rfl
  have hBridge2 : q11EdgeS003G017082P05LogP1 = N3.frac (27898590326048287032889) (5598201908817351153223225) := rfl
  have hBridge3 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt4 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge8 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge10 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge9.trans hBridge8
  have hInt11 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31339864611886234035628579997501935831306679400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27898590326048287032889 : Int) * (27898590326048287032889 : Int) * (31339864611886234035628579997501935831306679400625 : Int) = (778331342180675066573258930101173223367686321 : Int) * 5598201908817351153223225 * 5598201908817351153223225 := rfl
  have hBridge15 : (q11EdgeS003G017082P05LogP1 * (q11EdgeS003G017082P05LogY ^ 2)) = N3.frac (778331342180675066573258930101173223367686321) (31339864611886234035628579997501935831306679400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31339864611886234035628579997501935831306679400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31339864611886234035628579997501935831306679400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (778331342180675066573258930101173223367686321 : Int) * 31339864611886234035628579997501935831306679400625 = (778331342180675066573258930101173223367686321 : Int) * 31339864611886234035628579997501935831306679400625 := rfl
  have hBridge19 : (q11EdgeS003G017082P05LogP1 * (q11EdgeS003G017082P05LogY ^ 2)) = q11EdgeS003G017082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 1 q11EdgeS003G017082P05LogP1 q11EdgeS003G017082P05LogP2 q11EdgeS003G017082P05LogP1_exact hBridge19
theorem q11EdgeS003G017082P05LogP3_exact : (q11EdgeS003G017082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P05LogP3 := by
  have hBridge1 : q11EdgeS003G017082P05LogP3 = N3.frac (21714347253421960467568545327533546709181679039587372258721962411369) (175446889892338869339575408693183139937828752895116068923145626179829515625) := rfl
  have hBridge2 : q11EdgeS003G017082P05LogP2 = N3.frac (778331342180675066573258930101173223367686321) (31339864611886234035628579997501935831306679400625) := rfl
  have hBridge3 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt4 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge8 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge10 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge9.trans hBridge8
  have hInt11 : (31339864611886234035628579997501935831306679400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (175446889892338869339575408693183139937828752895116068923145626179829515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (778331342180675066573258930101173223367686321 : Int) * (27898590326048287032889 : Int) * (175446889892338869339575408693183139937828752895116068923145626179829515625 : Int) = (21714347253421960467568545327533546709181679039587372258721962411369 : Int) * 31339864611886234035628579997501935831306679400625 * 5598201908817351153223225 := rfl
  have hBridge15 : (q11EdgeS003G017082P05LogP2 * (q11EdgeS003G017082P05LogY ^ 2)) = N3.frac (21714347253421960467568545327533546709181679039587372258721962411369) (175446889892338869339575408693183139937828752895116068923145626179829515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (175446889892338869339575408693183139937828752895116068923145626179829515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (175446889892338869339575408693183139937828752895116068923145626179829515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21714347253421960467568545327533546709181679039587372258721962411369 : Int) * 175446889892338869339575408693183139937828752895116068923145626179829515625 = (21714347253421960467568545327533546709181679039587372258721962411369 : Int) * 175446889892338869339575408693183139937828752895116068923145626179829515625 := rfl
  have hBridge19 : (q11EdgeS003G017082P05LogP2 * (q11EdgeS003G017082P05LogY ^ 2)) = q11EdgeS003G017082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 2 q11EdgeS003G017082P05LogP2 q11EdgeS003G017082P05LogP3 q11EdgeS003G017082P05LogP2_exact hBridge19
theorem q11EdgeS003G017082P05LogP4_exact : (q11EdgeS003G017082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P05LogP4 := by
  have hBridge1 : q11EdgeS003G017082P05LogP4 = N3.frac (605799678220771098096451408439512247827337625877466308183002107030800809432358396650515041) (982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625) := rfl
  have hBridge2 : q11EdgeS003G017082P05LogP3 = N3.frac (21714347253421960467568545327533546709181679039587372258721962411369) (175446889892338869339575408693183139937828752895116068923145626179829515625) := rfl
  have hBridge3 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt4 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge8 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge10 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge9.trans hBridge8
  have hInt11 : (175446889892338869339575408693183139937828752895116068923145626179829515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21714347253421960467568545327533546709181679039587372258721962411369 : Int) * (27898590326048287032889 : Int) * (982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625 : Int) = (605799678220771098096451408439512247827337625877466308183002107030800809432358396650515041 : Int) * 175446889892338869339575408693183139937828752895116068923145626179829515625 * 5598201908817351153223225 := rfl
  have hBridge15 : (q11EdgeS003G017082P05LogP3 * (q11EdgeS003G017082P05LogY ^ 2)) = N3.frac (605799678220771098096451408439512247827337625877466308183002107030800809432358396650515041) (982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (605799678220771098096451408439512247827337625877466308183002107030800809432358396650515041 : Int) * 982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625 = (605799678220771098096451408439512247827337625877466308183002107030800809432358396650515041 : Int) * 982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625 := rfl
  have hBridge19 : (q11EdgeS003G017082P05LogP3 * (q11EdgeS003G017082P05LogY ^ 2)) = q11EdgeS003G017082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 3 q11EdgeS003G017082P05LogP3 q11EdgeS003G017082P05LogP4 q11EdgeS003G017082P05LogP3_exact hBridge19
theorem q11EdgeS003G017082P05LogP5_exact : (q11EdgeS003G017082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P05LogP5 := by
  have hBridge1 : q11EdgeS003G017082P05LogP5 = N3.frac (16900957042333169718600448269436375147847785107718845777599289613954338078635516092979997837079992093223556183449) (5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625) := rfl
  have hBridge2 : q11EdgeS003G017082P05LogP4 = N3.frac (605799678220771098096451408439512247827337625877466308183002107030800809432358396650515041) (982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625) := rfl
  have hBridge3 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt4 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge8 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge10 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge9.trans hBridge8
  have hInt11 : (982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (605799678220771098096451408439512247827337625877466308183002107030800809432358396650515041 : Int) * (27898590326048287032889 : Int) * (5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625 : Int) = (16900957042333169718600448269436375147847785107718845777599289613954338078635516092979997837079992093223556183449 : Int) * 982187113891359090702305105573693293527530109108579786835010380209949175916950634843517709250390625 * 5598201908817351153223225 := rfl
  have hBridge15 : (q11EdgeS003G017082P05LogP4 * (q11EdgeS003G017082P05LogY ^ 2)) = N3.frac (16900957042333169718600448269436375147847785107718845777599289613954338078635516092979997837079992093223556183449) (5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16900957042333169718600448269436375147847785107718845777599289613954338078635516092979997837079992093223556183449 : Int) * 5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625 = (16900957042333169718600448269436375147847785107718845777599289613954338078635516092979997837079992093223556183449 : Int) * 5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625 := rfl
  have hBridge19 : (q11EdgeS003G017082P05LogP4 * (q11EdgeS003G017082P05LogY ^ 2)) = q11EdgeS003G017082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 4 q11EdgeS003G017082P05LogP4 q11EdgeS003G017082P05LogP5 q11EdgeS003G017082P05LogP4_exact hBridge19
theorem q11EdgeS003G017082P05LogP6_exact : (q11EdgeS003G017082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P05LogP6 := by
  have hBridge1 : q11EdgeS003G017082P05LogP6 = N3.frac (471512876642193838248821326280458775892889454706988926975879713042166826603406285787776382402886005437741425136817098525833741180454161) (30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625) := rfl
  have hBridge2 : q11EdgeS003G017082P05LogP5 = N3.frac (16900957042333169718600448269436375147847785107718845777599289613954338078635516092979997837079992093223556183449) (5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625) := rfl
  have hBridge3 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hInt4 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge8 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge10 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge9.trans hBridge8
  have hInt11 : (5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16900957042333169718600448269436375147847785107718845777599289613954338078635516092979997837079992093223556183449 : Int) * (27898590326048287032889 : Int) * (30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625 : Int) = (471512876642193838248821326280458775892889454706988926975879713042166826603406285787776382402886005437741425136817098525833741180454161 : Int) * 5498481775802411536502882890041750521253090104463881399199784791258995595149116226652277459784818526314982283691559072265625 * 5598201908817351153223225 := rfl
  have hBridge15 : (q11EdgeS003G017082P05LogP5 * (q11EdgeS003G017082P05LogY ^ 2)) = N3.frac (471512876642193838248821326280458775892889454706988926975879713042166826603406285787776382402886005437741425136817098525833741180454161) (30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (471512876642193838248821326280458775892889454706988926975879713042166826603406285787776382402886005437741425136817098525833741180454161 : Int) * 30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625 = (471512876642193838248821326280458775892889454706988926975879713042166826603406285787776382402886005437741425136817098525833741180454161 : Int) * 30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625 := rfl
  have hBridge19 : (q11EdgeS003G017082P05LogP5 * (q11EdgeS003G017082P05LogY ^ 2)) = q11EdgeS003G017082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05LogY ^ 2) 5 q11EdgeS003G017082P05LogP5 q11EdgeS003G017082P05LogP6 q11EdgeS003G017082P05LogP5_exact hBridge19
def q11EdgeS003G017082P05LogPositive : QI := ⟨((229404886327 : Rat) / 274877906944), ((458809772655 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082P05LogPositive_exact : logPos q11EdgeS003G017082P05LogArgument q11EdgeS003G017082P05LogK = q11EdgeS003G017082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P05LogArgument q11EdgeS003G017082P05LogK q11EdgeS003G017082P05LogDown q11EdgeS003G017082P05LogUp q11EdgeS003G017082P05LogY q11EdgeS003G017082P05LogH0 q11EdgeS003G017082P05LogP6 q11EdgeS003G017082P05LogPositive
    q11EdgeS003G017082P05LogDown_exact q11EdgeS003G017082P05LogUp_exact q11EdgeS003G017082P05LogY_exact q11EdgeS003G017082P05LogH0_exact q11EdgeS003G017082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P05LogDown = N3.frac (1266540338859) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082P05LogUp = N3.frac (316635084715) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G017082P05LogY = N3.frac (167028711083) (2366051966635) := rfl
  have hBridge7 : q11EdgeS003G017082P05LogH0 = N3.frac (545256663256724253650172929785860365626271988742363697111495110471631708329490174944385539815062138137074558544667746626080516) (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875) := rfl
  have hBridge8 : q11EdgeS003G017082P05LogP6 = N3.frac (471512876642193838248821326280458775892889454706988926975879713042166826603406285787776382402886005437741425136817098525833741180454161) (30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1266540338859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266540338858 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2366051966635 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2366051966634 rfl
  have hInt15 : (0 : Int) * 2366051966635 ≤ (167028711083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167028711083 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G017082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (167028711083 : Int) * (545256663256724253650172929785860365626271988742363697111495110471631708329490174944385539815062138137074558544667746626080516 : Int) * (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 : Int) = (91073517673188017219933542442190116068771328362024094487343638445133340478148138999472897922733007122589662289987078001436250539659558828 : Int) * 2366051966635 * 544349695804438742113785406114133301604055920341924258520778694334640563919762506438575468518697034105183246085464348154296875 := rfl
  have hBridge21 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0) = N3.frac (91073517673188017219933542442190116068771328362024094487343638445133340478148138999472897922733007122589662289987078001436250539659558828) (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (91073517673188017219933542442190116068771328362024094487343638445133340478148138999472897922733007122589662289987078001436250539659558828 : Int) * (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 : Int) = (182147035346376034439867084884380232137542656724048188974687276890266680956296277998945795845466014245179324579974156002872501079319117656 : Int) * 1 * 1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) = N3.frac (182147035346376034439867084884380232137542656724048188974687276890266680956296277998945795845466014245179324579974156002872501079319117656) (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (72830891651820870842360084241624821189630067535897561783713687634998021263573130851852967522640567550051234034438046502863343343330219337431877045162557373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167028711083 : Int) * (471512876642193838248821326280458775892889454706988926975879713042166826603406285787776382402886005437741425136817098525833741180454161 : Int) * (72830891651820870842360084241624821189630067535897561783713687634998021263573130851852967522640567550051234034438046502863343343330219337431877045162557373046875 : Int) = (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363 : Int) * 2366051966635 * 30781611172894478915080637806476908200974496613519754127889109838675638164751154335904380774425174124975769219888061008138662582173467189922119140625 := rfl
  have hBridge31 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) = N3.frac (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363) (72830891651820870842360084241624821189630067535897561783713687634998021263573130851852967522640567550051234034438046502863343343330219337431877045162557373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2366051966635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (167028711083 : Int) * (167028711083 : Int) * (5598201908817351153223225 : Int) = (27898590326048287032889 : Int) * 2366051966635 * 2366051966635 := rfl
  have hBridge36 : (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) = N3.frac (27898590326048287032889) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G017082P05LogY ^ 2) = (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogY) := pow_two q11EdgeS003G017082P05LogY
  have hBridge38 : (q11EdgeS003G017082P05LogY ^ 2) = N3.frac (27898590326048287032889) (5598201908817351153223225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5598201908817351153223225 - (27898590326048287032889 : Int) * 1) * (5598201908817351153223225 : Int) = (5570303318491302866190336 : Int) * 1 * 5598201908817351153223225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2)) = N3.frac (5570303318491302866190336) (5598201908817351153223225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (72830891651820870842360084241624821189630067535897561783713687634998021263573130851852967522640567550051234034438046502863343343330219337431877045162557373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5598201908817351153223225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72467939539272967833165465727422752818594284382405125278118207508936190601961759657457975690037894584440118194452154441514525762499493771673991747993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5570303318491302866190336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363 : Int) * 5598201908817351153223225 * (72467939539272967833165465727422752818594284382405125278118207508936190601961759657457975690037894584440118194452154441514525762499493771673991747993600000000000 : Int) = (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363 : Int) * 72830891651820870842360084241624821189630067535897561783713687634998021263573130851852967522640567550051234034438046502863343343330219337431877045162557373046875 * (5570303318491302866190336 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))) = N3.frac (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363) (72467939539272967833165465727422752818594284382405125278118207508936190601961759657457975690037894584440118194452154441514525762499493771673991747993600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72467939539272967833165465727422752818594284382405125278118207508936190601961759657457975690037894584440118194452154441514525762499493771673991747993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363 : Int) * (36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000 : Int) = (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363 : Int) * 1 * 72467939539272967833165465727422752818594284382405125278118207508936190601961759657457975690037894584440118194452154441514525762499493771673991747993600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2)))) = N3.frac (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363) (36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G017082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G017082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G017082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((316635084715 : Int) * 1099511627776 - (1266540338859 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G017082P05LogUp - q11EdgeS003G017082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1266540338859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1266540338859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1266540338859 : Int) = (1 : Int) * 1099511627776 * (1266540338859 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G017082P05LogUp - q11EdgeS003G017082P05LogDown) / q11EdgeS003G017082P05LogDown) = N3.frac (1) (1266540338859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1195721002398003969247230184502475421506805692309684567088950423897447144932369034348056598885625260643261950208460548284989675081241647232620863841894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((182147035346376034439867084884380232137542656724048188974687276890266680956296277998945795845466014245179324579974156002872501079319117656 : Int) * 36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000 - (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363 : Int) * 1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625) * (1195721002398003969247230184502475421506805692309684567088950423897447144932369034348056598885625260643261950208460548284989675081241647232620863841894400000000000 : Int) = (169102372573875911787431342247972068175216891486406733383740204726398995685268223079497382800988223292011388727647888677929425020550133639282394806181209271538757 : Int) * 1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 * 36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) = N3.frac (169102372573875911787431342247972068175216891486406733383740204726398995685268223079497382800988223292011388727647888677929425020550133639282394806181209271538757) (1195721002398003969247230184502475421506805692309684567088950423897447144932369034348056598885625260643261950208460548284989675081241647232620863841894400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G017082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1195721002398003969247230184502475421506805692309684567088950423897447144932369034348056598885625260643261950208460548284989675081241647232620863841894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((169102372573875911787431342247972068175216891486406733383740204726398995685268223079497382800988223292011388727647888677929425020550133639282394806181209271538757 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1195721002398003969247230184502475421506805692309684567088950423897447144932369034348056598885625260643261950208460548284989675081241647232620863841894400000000000) * (11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 : Int) = (9745244278538710618790150380762471365658507871258575073267677954248155600246293580104829836677759456829037983206497217076007265555713521749458001558309862003224064213277 : Int) * 1195721002398003969247230184502475421506805692309684567088950423897447144932369034348056598885625260643261950208460548284989675081241647232620863841894400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) + ((q11EdgeS003G017082P05LogK : Rat) * L2.lo)) = N3.frac (9745244278538710618790150380762471365658507871258575073267677954248155600246293580104829836677759456829037983206497217076007265555713521749458001558309862003224064213277) (11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((182147035346376034439867084884380232137542656724048188974687276890266680956296277998945795845466014245179324579974156002872501079319117656 : Int) * 36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000 + (78756188044583213776145211972587623907305278084311067904734397499481029877027306732512630429382571907644479443238096895885829167323077424394166363 : Int) * 1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625) * (239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000 : Int) = (33820474514776221939168456948016258751841416453916923106418753851376141631100637765493853320646513825123945595478758642714535746989052420801487625858243857303743 : Int) * 1287959668295256294140707557080707251528822110417524793513302585742083839068199502701128337116529647812310486847566086237652453519384765625 * 36233969769636483916582732863711376409297142191202562639059103754468095300980879828728987845018947292220059097226077220757262881249746885836995873996800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) = N3.frac (33820474514776221939168456948016258751841416453916923106418753851376141631100637765493853320646513825123945595478758642714535746989052420801487625858243857303743) (239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1266540338859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((33820474514776221939168456948016258751841416453916923106418753851376141631100637765493853320646513825123945595478758642714535746989052420801487625858243857303743 : Int) * 1266540338859 + (1 : Int) * 239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000) * (239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000 : Int) = (33820474514965038823354744183609559927477442169214760741512768823737828246028492220267205221752171335360595674313728976144573403824105066234828815674563857303743 : Int) * 239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000 * 1266540338859 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) + ((q11EdgeS003G017082P05LogUp - q11EdgeS003G017082P05LogDown) / q11EdgeS003G017082P05LogDown)) = N3.frac (33820474514965038823354744183609559927477442169214760741512768823737828246028492220267205221752171335360595674313728976144573403824105066234828815674563857303743) (239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G017082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((33820474514965038823354744183609559927477442169214760741512768823737828246028492220267205221752171335360595674313728976144573403824105066234828815674563857303743 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000) * (11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 : Int) = (9745244278547980954049311510376472688230944878525855793436920582027450816183434092270221345004956746078448591046403286054881327555507000657433967840271304017018779680483 : Int) * 239144200479600793849446036900495084301361138461936913417790084779489428986473806869611319777125052128652390041692109656997935016248329446524172768378880000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) + ((q11EdgeS003G017082P05LogUp - q11EdgeS003G017082P05LogDown) / q11EdgeS003G017082P05LogDown)) + ((q11EdgeS003G017082P05LogK : Rat) * L2.hi)) = N3.frac (9745244278547980954049311510376472688230944878525855793436920582027450816183434092270221345004956746078448591046403286054881327555507000657433967840271304017018779680483) (11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (917619545308 : Int) * 11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 ≤ (9745244278538710618790150380762471365658507871258575073267677954248155600246293580104829836677759456829037983206497217076007265555713521749458001558309862003224064213277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8325213810750853962908152858394019843491470143293156627032710901407115325329062573215770847358519991686577673089489932336186616754232635284231406110823003194543101181952 rfl
  have hInt114 : (9745244278538710618790150380762471365658507871258575073267677954248155600246293580104829836677759456829037983206497217076007265555713521749458001558309862003224064213277 : Int) * 1099511627776 < ((917619545308 : Int)+1) * 11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3351749103292153549271829412137966694660929195668606723445320581966391949401103777839469376133914194282777309415007609509415678961017825971831717345176996805456898818047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) + ((q11EdgeS003G017082P05LogK : Rat) * L2.lo))) = N3.frac (917619545308) 1099511627776 := root129_rdn_cert (917619545308 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((917619545310 : Int)-1) * 11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 < (9745244278547980954049311510376472688230944878525855793436920582027450816183434092270221345004956746078448591046403286054881327555507000657433967840271304017018779680483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6841092307537346888885683330099098837008836942756909155255238363128389876402844075325080938380248480373931804488150455588658090977559770194083977310486053248976507895807 rfl
  have hInt118 : (9745244278547980954049311510376472688230944878525855793436920582027450816183434092270221345004956746078448591046403286054881327555507000657433967840271304017018779680483 : Int) * 1099511627776 ≤ (917619545310 : Int) * 11676962914043007512179982270531986538152399338961763350478031483373507274730166351055240223492434185969354982504497541845602295715250461256063123456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4835870606505660623294298940432887701143562396204854195222793120245117398327322275730159285112185705595423178016347086256944204737690691061979146145513946751023492104192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) + ((q11EdgeS003G017082P05LogUp - q11EdgeS003G017082P05LogDown) / q11EdgeS003G017082P05LogDown)) + ((q11EdgeS003G017082P05LogK : Rat) * L2.hi))) = N3.frac (917619545310) 1099511627776 := root129_rup_cert (917619545310 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G017082P05LogPositive.lo = N3.frac (229404886327) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G017082P05LogPositive.hi = N3.frac (458809772655) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (917619545308 : Int) * 274877906944 = (229404886327 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) + ((q11EdgeS003G017082P05LogK : Rat) * L2.lo))) = q11EdgeS003G017082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (917619545310 : Int) * 549755813888 = (458809772655 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P05LogY * q11EdgeS003G017082P05LogP6) / ((1 : Rat) - (q11EdgeS003G017082P05LogY ^ 2))))) + ((q11EdgeS003G017082P05LogUp - q11EdgeS003G017082P05LogDown) / q11EdgeS003G017082P05LogDown)) + ((q11EdgeS003G017082P05LogK : Rat) * L2.hi))) = q11EdgeS003G017082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G017082P05LogValue : QI := ⟨((229404886327 : Rat) / 274877906944), ((458809772655 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082P05LogValue_exact : logI q11EdgeS003G017082P05LogArgument = q11EdgeS003G017082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P05LogArgument q11EdgeS003G017082P05LogK q11EdgeS003G017082P05LogPositive q11EdgeS003G017082P05LogValue q11EdgeS003G017082P05LogK_exact q11EdgeS003G017082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P05LogArgument = N3.frac (14874681262933542882891081372158808765347689) (6456519585783657762482253086594343006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6456519585783657762482253086594343006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6456519585783657762482253086594343006249999 rfl
  have hInt7 : (0 : Int) * 6456519585783657762482253086594343006250000 < (14874681262933542882891081372158808765347689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14874681262933542882891081372158808765347688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P05LogPositive.lo = N3.frac (229404886327) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G017082P05LogPositive.hi = N3.frac (458809772655) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G017082P05LogValue.lo = N3.frac (229404886327) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G017082P05LogValue.hi = N3.frac (458809772655) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (229404886327 : Int) * 274877906944 = (229404886327 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G017082P05LogPositive.lo = q11EdgeS003G017082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (458809772655 : Int) * 549755813888 = (458809772655 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G017082P05LogPositive.hi = q11EdgeS003G017082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P05AtanMagnitude : Rat := ((3786499362551918651117 : Rat) / 732873686475000000000)
def q11EdgeS003G017082P05AtanReduced : Rat := ((732873686475000000000 : Rat) / 3786499362551918651117)
def q11EdgeS003G017082P05AtanRatio : Rat := ((-855004616651918651117 : Rat) / 15878871136682674604468)
def q11EdgeS003G017082P05AtanDown : Rat := ((-14800918619 : Rat) / 274877906944)
def q11EdgeS003G017082P05AtanUp : Rat := ((-59203674475 : Rat) / 1099511627776)
def q11EdgeS003G017082P05AtanIndex : Nat := 1
theorem q11EdgeS003G017082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P05AtanArgument = q11EdgeS003G017082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P05AtanArgument = N3.frac (3786499362551918651117) (732873686475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (732873686475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732873686474999999999 rfl
  have hInt5 : (0 : Int) * 732873686475000000000 ≤ (3786499362551918651117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3786499362551918651117 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P05AtanMagnitude = N3.frac (3786499362551918651117) (732873686475000000000) := rfl
  have hInt8 : (732873686475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (732873686475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3786499362551918651117 : Int) * 732873686475000000000 = (3786499362551918651117 : Int) * 732873686475000000000 := rfl
  have hBridge11 : q11EdgeS003G017082P05AtanArgument = q11EdgeS003G017082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P05AtanMagnitude = q11EdgeS003G017082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P05AtanMagnitude = N3.frac (3786499362551918651117) (732873686475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (732873686475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732873686474999999999 rfl
  have hInt5 : (1 : Int) * 732873686475000000000 < (3786499362551918651117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3053625676076918651116 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (732873686475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 732873686475000000000 * (3786499362551918651117 : Int) = (732873686475000000000 : Int) * 1 * (3786499362551918651117 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P05AtanMagnitude) = N3.frac (732873686475000000000) (3786499362551918651117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P05AtanReduced = N3.frac (732873686475000000000) (3786499362551918651117) := rfl
  have hInt14 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (732873686475000000000 : Int) * 3786499362551918651117 = (732873686475000000000 : Int) * 3786499362551918651117 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P05AtanMagnitude) = q11EdgeS003G017082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P05AtanIndex_exact : atIdx q11EdgeS003G017082P05AtanReduced = q11EdgeS003G017082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P05AtanReduced = N3.frac (732873686475000000000) (3786499362551918651117) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3786499362551918651117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3786499362551918651116 rfl
  have hInt12 : (1 : Int) * 3786499362551918651117 ≤ (732873686475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2076490129248081348883 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3786499362551918651117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3786499362551918651116 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (732873686475000000000 : Int) * 8 < (3 : Int) * 3786499362551918651117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5496508595855755953350 rfl
  have hBridge25 : q11EdgeS003G017082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P05AtanIndex]
theorem q11EdgeS003G017082P05AtanRatio_exact : (q11EdgeS003G017082P05AtanReduced - (q11EdgeS003G017082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P05AtanReduced * ((q11EdgeS003G017082P05AtanIndex : Rat) / 4)) = q11EdgeS003G017082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P05AtanReduced = N3.frac (732873686475000000000) (3786499362551918651117) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15145997450207674604468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((732873686475000000000 : Int) * 4 - (1 : Int) * 3786499362551918651117) * (15145997450207674604468 : Int) = (-855004616651918651117 : Int) * 3786499362551918651117 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P05AtanReduced - ((q11EdgeS003G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-855004616651918651117) (15145997450207674604468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (732873686475000000000 : Int) * (1 : Int) * (3786499362551918651117 : Int) = (183218421618750000000 : Int) * 3786499362551918651117 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P05AtanReduced * ((q11EdgeS003G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (183218421618750000000) (3786499362551918651117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3786499362551918651117 + (183218421618750000000 : Int) * 1) * (3786499362551918651117 : Int) = (3969717784170668651117 : Int) * 1 * 3786499362551918651117 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P05AtanReduced * ((q11EdgeS003G017082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3969717784170668651117) (3786499362551918651117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15145997450207674604468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3786499362551918651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15878871136682674604468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3969717784170668651117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-855004616651918651117 : Int) * 3786499362551918651117 * (15878871136682674604468 : Int) = (-855004616651918651117 : Int) * 15145997450207674604468 * (3969717784170668651117 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P05AtanReduced - ((q11EdgeS003G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P05AtanReduced * ((q11EdgeS003G017082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-855004616651918651117) (15878871136682674604468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P05AtanRatio = N3.frac (-855004616651918651117) (15878871136682674604468) := rfl
  have hInt35 : (15878871136682674604468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15878871136682674604468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-855004616651918651117 : Int) * 15878871136682674604468 = (-855004616651918651117 : Int) * 15878871136682674604468 := rfl
  have hBridge38 : ((q11EdgeS003G017082P05AtanReduced - ((q11EdgeS003G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P05AtanReduced * ((q11EdgeS003G017082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P05AtanDown_exact : rdn q11EdgeS003G017082P05AtanRatio = q11EdgeS003G017082P05AtanDown := by
  have hBridge1 : q11EdgeS003G017082P05AtanRatio = N3.frac (-855004616651918651117) (15878871136682674604468) := rfl
  have hInt2 : 0 < (15878871136682674604468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-59203674476 : Int) * 15878871136682674604468 ≤ (-855004616651918651117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11567218508768616532976 rfl
  have hInt4 : (-855004616651918651117 : Int) * 1099511627776 < ((-59203674476 : Int)+1) * 15878871136682674604468 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4311652627914058071491 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P05AtanRatio) = N3.frac (-59203674476) 1099511627776 := root129_rdn_cert (-59203674476 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59203674476 : Int) * 274877906944 = (-14800918619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P05AtanRatio) = q11EdgeS003G017082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P05AtanUp_exact : rup q11EdgeS003G017082P05AtanRatio = q11EdgeS003G017082P05AtanUp := by
  have hBridge1 : q11EdgeS003G017082P05AtanRatio = N3.frac (-855004616651918651117) (15878871136682674604468) := rfl
  have hInt2 : 0 < (15878871136682674604468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-59203674475 : Int)-1) * 15878871136682674604468 < (-855004616651918651117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11567218508768616532975 rfl
  have hInt4 : (-855004616651918651117 : Int) * 1099511627776 ≤ (-59203674475 : Int) * 15878871136682674604468 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4311652627914058071492 rfl
  have hBridge5 : (rup q11EdgeS003G017082P05AtanRatio) = N3.frac (-59203674475) 1099511627776 := root129_rup_cert (-59203674475 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P05AtanUp = N3.frac (-59203674475) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59203674475 : Int) * 1099511627776 = (-59203674475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P05AtanRatio) = q11EdgeS003G017082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P05AtanH0 : Rat := ((8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G017082P05AtanH1 : Rat := ((37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G017082P05AtanH2 : Rat := ((298314208339119392930298983340734697065794357261567125370540987693948333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G017082P05AtanH3 : Rat := ((563918586533059440024209548182154669791677005135 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G017082P05AtanH4 : Rat := ((829164896257361209806047 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G017082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P05AtanP1 : Rat := ((219067191966260867161 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G017082P05AtanP2 : Rat := ((47990434595982589818028892908727688199921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G017082P05AtanP3 : Rat := ((10513129748182404784488182650781961291620559517177492591694281 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G017082P05AtanP4 : Rat := ((2303081812711282638817622556663604903327581363654006992529711536236840265264406241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G017082P05AtanP5 : Rat := ((504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G017082P05AtanP6 : Rat := ((110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G017082P05AtanH6_exact : hsum (-q11EdgeS003G017082P05AtanDown ^ 2) 6 0 = q11EdgeS003G017082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge8 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (-219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P05AtanH5_exact : hsum (-q11EdgeS003G017082P05AtanDown ^ 2) 5 1 = q11EdgeS003G017082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge8 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (-219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-219067191966260867161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH6)) = q11EdgeS003G017082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P05AtanDown ^ 2) 5 0 q11EdgeS003G017082P05AtanH6 q11EdgeS003G017082P05AtanH5 q11EdgeS003G017082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32c2e0c40b11a343 : q11EdgeS003G017082P05AtanH4 = N3.frac (829164896257361209806047) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanH4_exact : hsum (-q11EdgeS003G017082P05AtanDown ^ 2) 4 2 = q11EdgeS003G017082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge8 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (-219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P05AtanH4 = N3.frac (829164896257361209806047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_32c2e0c40b11a343
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-219067191966260867161 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-219067191966260867161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH5) = N3.frac (-219067191966260867161) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-219067191966260867161 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829164896257361209806047 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH5)) = N3.frac (829164896257361209806047) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829164896257361209806047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829164896257361209806047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH5)) = q11EdgeS003G017082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P05AtanDown ^ 2) 4 1 q11EdgeS003G017082P05AtanH5 q11EdgeS003G017082P05AtanH4 q11EdgeS003G017082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec7cdc0bc20abe5d : q11EdgeS003G017082P05AtanH3 = N3.frac (563918586533059440024209548182154669791677005135) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanH3_exact : hsum (-q11EdgeS003G017082P05AtanDown ^ 2) 3 3 = q11EdgeS003G017082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge8 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (-219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P05AtanH3 = N3.frac (563918586533059440024209548182154669791677005135) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ec7cdc0bc20abe5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P05AtanH4 = N3.frac (829164896257361209806047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_32c2e0c40b11a343
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-219067191966260867161 : Int) * (829164896257361209806047 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-181642825500096124981670817120772030841522567 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH4) = N3.frac (-181642825500096124981670817120772030841522567) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-181642825500096124981670817120772030841522567 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563918586533059440024209548182154669791677005135 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH4)) = N3.frac (563918586533059440024209548182154669791677005135) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563918586533059440024209548182154669791677005135 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563918586533059440024209548182154669791677005135 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH4)) = q11EdgeS003G017082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P05AtanDown ^ 2) 3 2 q11EdgeS003G017082P05AtanH4 q11EdgeS003G017082P05AtanH3 q11EdgeS003G017082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_21adb44f89c3f934 : q11EdgeS003G017082P05AtanH2 = N3.frac (298314208339119392930298983340734697065794357261567125370540987693948333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanH2_exact : hsum (-q11EdgeS003G017082P05AtanDown ^ 2) 2 4 = q11EdgeS003G017082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge8 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (-219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P05AtanH2 = N3.frac (298314208339119392930298983340734697065794357261567125370540987693948333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21adb44f89c3f934
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P05AtanH3 = N3.frac (563918586533059440024209548182154669791677005135) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ec7cdc0bc20abe5d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-219067191966260867161 : Int) * (563918586533059440024209548182154669791677005135 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-123536061249380222593775988827793568698860019112548459987168549871735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH3) = N3.frac (-123536061249380222593775988827793568698860019112548459987168549871735) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-123536061249380222593775988827793568698860019112548459987168549871735 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298314208339119392930298983340734697065794357261567125370540987693948333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH3)) = N3.frac (298314208339119392930298983340734697065794357261567125370540987693948333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298314208339119392930298983340734697065794357261567125370540987693948333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298314208339119392930298983340734697065794357261567125370540987693948333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH3)) = q11EdgeS003G017082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P05AtanDown ^ 2) 2 3 q11EdgeS003G017082P05AtanH3 q11EdgeS003G017082P05AtanH2 q11EdgeS003G017082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_72abf977d3744878 : q11EdgeS003G017082P05AtanH1 = N3.frac (37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanH1_exact : hsum (-q11EdgeS003G017082P05AtanDown ^ 2) 1 5 = q11EdgeS003G017082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge8 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (-219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P05AtanH1 = N3.frac (37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_72abf977d3744878
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P05AtanH2 = N3.frac (298314208339119392930298983340734697065794357261567125370540987693948333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21adb44f89c3f934
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-219067191966260867161 : Int) * (298314208339119392930298983340734697065794357261567125370540987693948333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-65350855944489006459070579242553134436254513150577060331731736182827767222290548916510392613 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH2) = N3.frac (-65350855944489006459070579242553134436254513150577060331731736182827767222290548916510392613) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-65350855944489006459070579242553134436254513150577060331731736182827767222290548916510392613 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH2)) = N3.frac (37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH2)) = q11EdgeS003G017082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P05AtanDown ^ 2) 1 4 q11EdgeS003G017082P05AtanH2 q11EdgeS003G017082P05AtanH1 q11EdgeS003G017082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43f8afc78c0240fd : q11EdgeS003G017082P05AtanH0 = N3.frac (8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanH0_exact : hsum (-q11EdgeS003G017082P05AtanDown ^ 2) 0 6 = q11EdgeS003G017082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge8 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (-219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P05AtanH0 = N3.frac (8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_43f8afc78c0240fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P05AtanH1 = N3.frac (37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_72abf977d3744878
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-219067191966260867161 : Int) * (37579073986716813867781805742562755281794881401795924851424143767886138652404171781352673115867 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8232342214962412343997171548152769957150355551918130632279061134504055645388301547006331262738041234100019248343587 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH1) = N3.frac (-8232342214962412343997171548152769957150355551918130632279061134504055645388301547006331262738041234100019248343587) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8232342214962412343997171548152769957150355551918130632279061134504055645388301547006331262738041234100019248343587 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH1)) = N3.frac (8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P05AtanDown ^ 2)) * q11EdgeS003G017082P05AtanH1)) = q11EdgeS003G017082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P05AtanDown ^ 2) 0 5 q11EdgeS003G017082P05AtanH1 q11EdgeS003G017082P05AtanH0 q11EdgeS003G017082P05AtanH1_exact hBridge33
theorem q11EdgeS003G017082P05AtanP0_exact : (q11EdgeS003G017082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3f7ff49857abc83d : q11EdgeS003G017082P05AtanP1 = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanP1_exact : (q11EdgeS003G017082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P05AtanP1 = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3f7ff49857abc83d
  have hBridge2 : q11EdgeS003G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge10 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (219067191966260867161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P05AtanP0 * (q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219067191966260867161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (219067191966260867161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P05AtanP0 * (q11EdgeS003G017082P05AtanDown ^ 2)) = q11EdgeS003G017082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05AtanDown ^ 2) 0 q11EdgeS003G017082P05AtanP0 q11EdgeS003G017082P05AtanP1 q11EdgeS003G017082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1b2c4b99c713982 : q11EdgeS003G017082P05AtanP2 = N3.frac (47990434595982589818028892908727688199921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanP2_exact : (q11EdgeS003G017082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P05AtanP2 = N3.frac (47990434595982589818028892908727688199921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b1b2c4b99c713982
  have hBridge2 : q11EdgeS003G017082P05AtanP1 = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3f7ff49857abc83d
  have hBridge3 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge10 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219067191966260867161 : Int) * (219067191966260867161 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (47990434595982589818028892908727688199921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P05AtanP1 * (q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (47990434595982589818028892908727688199921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47990434595982589818028892908727688199921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (47990434595982589818028892908727688199921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P05AtanP1 * (q11EdgeS003G017082P05AtanDown ^ 2)) = q11EdgeS003G017082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05AtanDown ^ 2) 1 q11EdgeS003G017082P05AtanP1 q11EdgeS003G017082P05AtanP2 q11EdgeS003G017082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ced4255d5ed97475 : q11EdgeS003G017082P05AtanP3 = N3.frac (10513129748182404784488182650781961291620559517177492591694281) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanP3_exact : (q11EdgeS003G017082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P05AtanP3 = N3.frac (10513129748182404784488182650781961291620559517177492591694281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ced4255d5ed97475
  have hBridge2 : q11EdgeS003G017082P05AtanP2 = N3.frac (47990434595982589818028892908727688199921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b1b2c4b99c713982
  have hBridge3 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge10 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47990434595982589818028892908727688199921 : Int) * (219067191966260867161 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10513129748182404784488182650781961291620559517177492591694281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P05AtanP2 * (q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (10513129748182404784488182650781961291620559517177492591694281) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10513129748182404784488182650781961291620559517177492591694281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10513129748182404784488182650781961291620559517177492591694281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P05AtanP2 * (q11EdgeS003G017082P05AtanDown ^ 2)) = q11EdgeS003G017082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05AtanDown ^ 2) 2 q11EdgeS003G017082P05AtanP2 q11EdgeS003G017082P05AtanP3 q11EdgeS003G017082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_de8332013fc9583e : q11EdgeS003G017082P05AtanP4 = N3.frac (2303081812711282638817622556663604903327581363654006992529711536236840265264406241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanP4_exact : (q11EdgeS003G017082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P05AtanP4 = N3.frac (2303081812711282638817622556663604903327581363654006992529711536236840265264406241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_de8332013fc9583e
  have hBridge2 : q11EdgeS003G017082P05AtanP3 = N3.frac (10513129748182404784488182650781961291620559517177492591694281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ced4255d5ed97475
  have hBridge3 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge10 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10513129748182404784488182650781961291620559517177492591694281 : Int) * (219067191966260867161 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2303081812711282638817622556663604903327581363654006992529711536236840265264406241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P05AtanP3 * (q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (2303081812711282638817622556663604903327581363654006992529711536236840265264406241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2303081812711282638817622556663604903327581363654006992529711536236840265264406241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2303081812711282638817622556663604903327581363654006992529711536236840265264406241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P05AtanP3 * (q11EdgeS003G017082P05AtanDown ^ 2)) = q11EdgeS003G017082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05AtanDown ^ 2) 3 q11EdgeS003G017082P05AtanP3 q11EdgeS003G017082P05AtanP4 q11EdgeS003G017082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_41b5ddcea2a20df2 : q11EdgeS003G017082P05AtanP5 = N3.frac (504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanP5_exact : (q11EdgeS003G017082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P05AtanP5 = N3.frac (504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_41b5ddcea2a20df2
  have hBridge2 : q11EdgeS003G017082P05AtanP4 = N3.frac (2303081812711282638817622556663604903327581363654006992529711536236840265264406241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_de8332013fc9583e
  have hBridge3 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge10 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2303081812711282638817622556663604903327581363654006992529711536236840265264406241 : Int) * (219067191966260867161 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P05AtanP4 * (q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P05AtanP4 * (q11EdgeS003G017082P05AtanDown ^ 2)) = q11EdgeS003G017082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05AtanDown ^ 2) 4 q11EdgeS003G017082P05AtanP4 q11EdgeS003G017082P05AtanP5 q11EdgeS003G017082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1db541dc4d37e80 : q11EdgeS003G017082P05AtanP6 = N3.frac (110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanP6_exact : (q11EdgeS003G017082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P05AtanP6 = N3.frac (110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d1db541dc4d37e80
  have hBridge2 : q11EdgeS003G017082P05AtanP5 = N3.frac (504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_41b5ddcea2a20df2
  have hBridge3 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14800918619 : Int) * (-14800918619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219067191966260867161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P05AtanDown ^ 2) = (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanDown) := pow_two q11EdgeS003G017082P05AtanDown
  have hBridge10 : (q11EdgeS003G017082P05AtanDown ^ 2) = N3.frac (219067191966260867161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (504529665579226611185975889899014589435968535017233150640945574457816025688563096887765472376440351801 : Int) * (219067191966260867161 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P05AtanP5 * (q11EdgeS003G017082P05AtanDown ^ 2)) = N3.frac (110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P05AtanP5 * (q11EdgeS003G017082P05AtanDown ^ 2)) = q11EdgeS003G017082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P05AtanDown ^ 2) 5 q11EdgeS003G017082P05AtanP5 q11EdgeS003G017082P05AtanP6 q11EdgeS003G017082P05AtanP5_exact hBridge19
def q11EdgeS003G017082P05AtanSeries : QI := ⟨((-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611 : Rat) / (45045 * 2 ^ 494)), ((-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G017082P05AtanShifted : QI := ⟨((42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G017082P05AtanPositive : QI := ⟨((303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G017082P05AtanValue : QI := ⟨((758449247159 : Rat) / 549755813888), ((94806155895 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_73ba6a264908497a : q11EdgeS003G017082P05AtanSeries.lo = N3.frac (-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fc3d1f34791b84f : q11EdgeS003G017082P05AtanSeries.hi = N3.frac (-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanSeries_exact : atser q11EdgeS003G017082P05AtanRatio = q11EdgeS003G017082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P05AtanRatio q11EdgeS003G017082P05AtanDown q11EdgeS003G017082P05AtanUp q11EdgeS003G017082P05AtanH0 q11EdgeS003G017082P05AtanP6 q11EdgeS003G017082P05AtanSeries
    q11EdgeS003G017082P05AtanDown_exact q11EdgeS003G017082P05AtanUp_exact q11EdgeS003G017082P05AtanH0_exact q11EdgeS003G017082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P05AtanDown = N3.frac (-14800918619) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G017082P05AtanUp = N3.frac (-59203674475) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P05AtanH0 = N3.frac (8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_43f8afc78c0240fd
  have hBridge7 : q11EdgeS003G017082P05AtanP6 = N3.frac (110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d1db541dc4d37e80
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14800918619 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14800918618 rfl
  have hBridge11 : q11EdgeS003G017082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-14800918619 : Int) * (8524764624691716992065182450139198594705430680208255163395273229222460065494476371487395704560776502228085354902476253 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-126174347456192181162936234187897303622114243775108198645399986794990964076361154768403355807454220148925363514097283702233054607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanH0) = N3.frac (-126174347456192181162936234187897303622114243775108198645399986794990964076361154768403355807454220148925363514097283702233054607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G017082P05AtanDown) = N3.frac (14800918619) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14800918619) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14800918619 : Int) * (110525897102117833835993755466190845791616399238399749432654294797591318470991963857497254419130808078150906748626168106961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1635884808300413991155108167647277114484492957593368271142707638459984181910063569257806175673493207080419362787473804204943048406859 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G017082P05AtanDown) * q11EdgeS003G017082P05AtanP6) = N3.frac (1635884808300413991155108167647277114484492957593368271142707638459984181910063569257806175673493207080419362787473804204943048406859) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1635884808300413991155108167647277114484492957593368271142707638459984181910063569257806175673493207080419362787473804204943048406859 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1635884808300413991155108167647277114484492957593368271142707638459984181910063569257806175673493207080419362787473804204943048406859 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G017082P05AtanDown) * q11EdgeS003G017082P05AtanP6) / (13 : Rat)) = N3.frac (1635884808300413991155108167647277114484492957593368271142707638459984181910063569257806175673493207080419362787473804204943048406859) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-126174347456192181162936234187897303622114243775108198645399986794990964076361154768403355807454220148925363514097283702233054607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1635884808300413991155108167647277114484492957593368271142707638459984181910063569257806175673493207080419362787473804204943048406859 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanH0) - (((-q11EdgeS003G017082P05AtanDown) * q11EdgeS003G017082P05AtanP6) / (13 : Rat))) = N3.frac (-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-126174347456192181162936234187897303622114243775108198645399986794990964076361154768403355807454220148925363514097283702233054607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1635884808300413991155108167647277114484492957593368271142707638459984181910063569257806175673493207080419362787473804204943048406859 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-123935033960414728434068754174033387370098428786155196940869236465463892576604328923708125932623063233672897732421936004400414701248758188933002548107741 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanH0) + (((-q11EdgeS003G017082P05AtanDown) * q11EdgeS003G017082P05AtanP6) / (13 : Rat))) = N3.frac (-123935033960414728434068754174033387370098428786155196940869236465463892576604328923708125932623063233672897732421936004400414701248758188933002548107741) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-59203674475 : Int) * 274877906944 - (-14800918619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G017082P05AtanUp - q11EdgeS003G017082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-123935033960414728434068754174033387370098428786155196940869236465463892576604328923708125932623063233672897732421936004400414701248758188933002548107741 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanH0) + (((-q11EdgeS003G017082P05AtanDown) * q11EdgeS003G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P05AtanUp - q11EdgeS003G017082P05AtanDown)) = N3.frac (-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G017082P05AtanSeries.lo = N3.frac (-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73ba6a264908497a
  have hBridge53 : q11EdgeS003G017082P05AtanSeries.hi = N3.frac (-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2fc3d1f34791b84f
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanH0) - (((-q11EdgeS003G017082P05AtanDown) * q11EdgeS003G017082P05AtanP6) / (13 : Rat))) = q11EdgeS003G017082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G017082P05AtanDown * q11EdgeS003G017082P05AtanH0) + (((-q11EdgeS003G017082P05AtanDown) * q11EdgeS003G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P05AtanUp - q11EdgeS003G017082P05AtanDown)) = q11EdgeS003G017082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_05813451ff4a9dca : q11EdgeS003G017082P05AtanShifted.lo = N3.frac (42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f298e19547a00fb : q11EdgeS003G017082P05AtanShifted.hi = N3.frac (42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanShifted_exact : atanS q11EdgeS003G017082P05AtanReduced = q11EdgeS003G017082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P05AtanReduced q11EdgeS003G017082P05AtanRatio q11EdgeS003G017082P05AtanIndex q11EdgeS003G017082P05AtanSeries q11EdgeS003G017082P05AtanShifted
    q11EdgeS003G017082P05AtanIndex_exact q11EdgeS003G017082P05AtanRatio_exact q11EdgeS003G017082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P05AtanSeries.lo = N3.frac (-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73ba6a264908497a
  have hBridge9 : q11EdgeS003G017082P05AtanSeries.hi = N3.frac (-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2fc3d1f34791b84f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-123935033960414739770750475695902346074998030581785600318405432587506011595568263451398506569363598190269695149729861071706598818442221329188328007640611 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P05AtanSeries.lo) = N3.frac (42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-123935033958319339612571434981406552750814258274157771334970980975839590111190447532791773327424453577391203024538124946112142062207729956589901928618461 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P05AtanSeries.hi) = N3.frac (42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P05AtanShifted.lo = N3.frac (42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05813451ff4a9dca
  have hBridge21 : q11EdgeS003G017082P05AtanShifted.hi = N3.frac (42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f298e19547a00fb
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P05AtanSeries.lo) = q11EdgeS003G017082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P05AtanSeries.hi) = q11EdgeS003G017082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6f775f0723da2b7b : q11EdgeS003G017082P05AtanPositive.lo = N3.frac (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1021da68d111ee4 : q11EdgeS003G017082P05AtanPositive.hi = N3.frac (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P05AtanPositive_exact : atanP q11EdgeS003G017082P05AtanMagnitude = q11EdgeS003G017082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P05AtanMagnitude q11EdgeS003G017082P05AtanReduced q11EdgeS003G017082P05AtanShifted q11EdgeS003G017082P05AtanPositive
    q11EdgeS003G017082P05AtanReduced_exact q11EdgeS003G017082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P05AtanMagnitude = N3.frac (3786499362551918651117) (732873686475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (732873686475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732873686474999999999 rfl
  have hInt7 : (1 : Int) * 732873686475000000000 < (3786499362551918651117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3053625676076918651116 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P05AtanShifted.lo = N3.frac (42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05813451ff4a9dca
  have hBridge24 : q11EdgeS003G017082P05AtanShifted.hi = N3.frac (42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f298e19547a00fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (42006719545710924292903514826554157003821250847805091867362436729393004101851801541243952038125679549048824625020524120407925283626276948019858282270819268748472749747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P05AtanShifted.hi) = N3.frac (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (42006719545511091361119185463456766182517451565082351302773231069355798462542022823871219248009902315994101334472926983976337626633514658609744512948727309241939652941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P05AtanShifted.lo) = N3.frac (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P05AtanPositive.lo = N3.frac (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f775f0723da2b7b
  have hBridge46 : q11EdgeS003G017082P05AtanPositive.hi = N3.frac (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1021da68d111ee4
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P05AtanShifted.hi) = q11EdgeS003G017082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P05AtanShifted.lo) = q11EdgeS003G017082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P05AtanValue_exact : atanI q11EdgeS003G017082P05AtanArgument = q11EdgeS003G017082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P05AtanArgument q11EdgeS003G017082P05AtanMagnitude q11EdgeS003G017082P05AtanPositive q11EdgeS003G017082P05AtanValue
    q11EdgeS003G017082P05AtanMagnitude_exact q11EdgeS003G017082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P05AtanArgument = N3.frac (3786499362551918651117) (732873686475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (732873686475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732873686474999999999 rfl
  have hInt7 : (0 : Int) * 732873686475000000000 ≤ (3786499362551918651117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3786499362551918651117 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P05AtanPositive.lo = N3.frac (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f775f0723da2b7b
  have hBridge10 : q11EdgeS003G017082P05AtanPositive.hi = N3.frac (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1021da68d111ee4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1516898494318 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80416365675182528053900731258251678339583700565424885796908939143676698907934441507909557525645870448554482585061737183856165705941206731952401096117645503177601056768 rfl
  have hInt13 : (303124632677156340007278479430797576098521724499414711434445537946986812939674957913492250137787883098750977588854726314619990186075789464654088515258266369528535183693 : Int) * 1099511627776 < ((1516898494318 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139301077213854768918886842516800159539237554647612029031920319053705910428216093426964174368877560552843023840506639891652356269798700786206725431882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P05AtanPositive.lo) = N3.frac (1516898494318) 1099511627776 := root129_rdn_cert (1516898494318 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1516898494320 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80417556103492993677367257334005640508788834440226817771588845545351270689532508220050061786603413044260827843459627016510185931558583861005843489181535917718963748863 rfl
  have hInt17 : (303124632677356172940161396008340153404689461651012711188428849883089203153128882921851895974584413006480069538874940606058565375196393639441744894459057866625863913139 : Int) * 1099511627776 ≤ (1516898494320 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139299886785544303295420316441046197370032420772810097057240412652031338646618026714823670107920017957136678582108750058998336044181323657153283038818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G017082P05AtanPositive.hi) = N3.frac (1516898494320) 1099511627776 := root129_rup_cert (1516898494320 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P05AtanValue.lo = N3.frac (758449247159) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G017082P05AtanValue.hi = N3.frac (94806155895) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1516898494318 : Int) * 549755813888 = (758449247159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P05AtanPositive.lo) = q11EdgeS003G017082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1516898494320 : Int) * 68719476736 = (94806155895 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P05AtanPositive.hi) = q11EdgeS003G017082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P05 : EV := ⟨⟨((-32328281275 : Rat) / 68719476736), ((-517252500397 : Rat) / 1099511627776)⟩, ⟨((229404886327 : Rat) / 549755813888), ((458809772655 : Rat) / 1099511627776)⟩, ⟨((758449247159 : Rat) / 549755813888), ((94806155895 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G017082P05AtU_exact : edge q11EdgeS003G017082P05U q11EdgeS003G017082Y = q11EdgeS003G017082P05 := by
  refine q11Edge082_exact q11EdgeS003G017082P05U q11EdgeS003G017082Y q11EdgeS003G017082P05LogArgument q11EdgeS003G017082P05AtanArgument q11EdgeS003G017082P05LogValue q11EdgeS003G017082P05AtanValue q11EdgeS003G017082P05
    q11EdgeS003G017082P05LogArgument_exact q11EdgeS003G017082P05AtanArgument_exact q11EdgeS003G017082P05LogValue_exact q11EdgeS003G017082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P05U = N3.frac (3786499362551918651117) (2540968237854156602500) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (2540968237854156602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2540968237854156602499 rfl
  have hInt18 : (0 : Int) * 2540968237854156602500 ≤ (3786499362551918651117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3786499362551918651117 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P05LogValue.lo = N3.frac (229404886327) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G017082P05LogValue.hi = N3.frac (458809772655) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (229404886327 : Int) * (549755813888 : Int) = (229404886327 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.lo) = N3.frac (229404886327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (458809772655 : Int) * (1099511627776 : Int) = (458809772655 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.hi) = N3.frac (458809772655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P05AtanValue.lo = N3.frac (758449247159) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G017082P05AtanValue.hi = N3.frac (94806155895) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((229404886327 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-320350927561 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.lo) - (1 : Rat)) = N3.frac (-320350927561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3786499362551918651117 : Int) * (-320350927561 : Int) * (1396912061665069033651196395520000 : Int) = (-1213008583002642367905546898735637 : Int) * 2540968237854156602500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1213008583002642367905546898735637) (1396912061665069033651196395520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (758449247159 : Int) * (4365350192703340730159988736 : Int) = (1737023424280014845232890625 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P05AtanValue.lo) = N3.frac (1737023424280014845232890625) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1396912061665069033651196395520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1213008583002642367905546898735637 : Int) * 4365350192703340730159988736 + (1737023424280014845232890625 : Int) * 1396912061665069033651196395520000) * (1396912061665069033651196395520000 : Int) = (-657161087233037617431021898735637 : Int) * 1396912061665069033651196395520000 * 4365350192703340730159988736 := rfl
  have hBridge57 : ((q11EdgeS003G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P05AtanValue.lo)) = N3.frac (-657161087233037617431021898735637) (1396912061665069033651196395520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((458809772655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-640701855121 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.hi) - (1 : Rat)) = N3.frac (-640701855121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3786499362551918651117 : Int) * (-640701855121 : Int) * (2793824123330138067302392791040000 : Int) = (-2426017166001498236448541878820157 : Int) * 2540968237854156602500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2426017166001498236448541878820157) (2793824123330138067302392791040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (545668774087917591269998592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (94806155895 : Int) * (545668774087917591269998592 : Int) = (217127928035288134437890625 : Int) * 1016387295141662641 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P05AtanValue.hi) = N3.frac (217127928035288134437890625) (545668774087917591269998592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (545668774087917591269998592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2793824123330138067302392791040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2426017166001498236448541878820157 : Int) * 545668774087917591269998592 + (217127928035288134437890625 : Int) * 2793824123330138067302392791040000) * (2793824123330138067302392791040000 : Int) = (-1314322174460822988126541878820157 : Int) * 2793824123330138067302392791040000 * 545668774087917591269998592 := rfl
  have hBridge77 : ((q11EdgeS003G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P05AtanValue.hi)) = N3.frac (-1314322174460822988126541878820157) (2793824123330138067302392791040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1396912061665069033651196395520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-517252500400 : Int) * 1396912061665069033651196395520000 ≤ (-657161087233037617431021898735637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532822408069437756264884037746688 rfl
  have hInt80 : (-657161087233037617431021898735637 : Int) * 1099511627776 < ((-517252500400 : Int)+1) * 1396912061665069033651196395520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864089653595631277386312357773311 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P05AtanValue.lo))) = N3.frac (-517252500400) 1099511627776 := root129_rdn_cert (-517252500400 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2793824123330138067302392791040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-517252500397 : Int)-1) * 2793824123330138067302392791040000 < (-1314322174460822988126541878820157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252902927111496082385769404039167 rfl
  have hInt84 : (-1314322174460822988126541878820157 : Int) * 1099511627776 ≤ (-517252500397 : Int) * 2793824123330138067302392791040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1540921196218641984916623387000832 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P05AtanValue.hi))) = N3.frac (-517252500397) 1099511627776 := root129_rup_cert (-517252500397 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P05.g.lo = N3.frac (-32328281275) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-517252500400 : Int) * 68719476736 = (-32328281275 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P05AtanValue.lo))) = q11EdgeS003G017082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P05.g.hi = N3.frac (-517252500397) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-517252500397 : Int) * 1099511627776 = (-517252500397 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P05AtanValue.hi))) = q11EdgeS003G017082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P05.l.lo = N3.frac (229404886327) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (229404886327 : Int) * 549755813888 = (229404886327 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.lo) = q11EdgeS003G017082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P05.l.hi = N3.frac (458809772655) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (458809772655 : Int) * 1099511627776 = (458809772655 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P05LogValue.hi) = q11EdgeS003G017082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P05.a.lo = N3.frac (758449247159) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (758449247159 : Int) * 549755813888 = (758449247159 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G017082P05AtanValue.lo = q11EdgeS003G017082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P05.a.hi = N3.frac (94806155895) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (94806155895 : Int) * 68719476736 = (94806155895 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G017082P05AtanValue.hi = q11EdgeS003G017082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P05_exact : edge (q11EdgeS003G017082X - pinnedEdge 5) q11EdgeS003G017082Y = q11EdgeS003G017082P05 := by
  rw [q11EdgeS003G017082P05U_exact]
  exact q11EdgeS003G017082P05AtU_exact

end Li2Lean.P0.Q11Data
end
