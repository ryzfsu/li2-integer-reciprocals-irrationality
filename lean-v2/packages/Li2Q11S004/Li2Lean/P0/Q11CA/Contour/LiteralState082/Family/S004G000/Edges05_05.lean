/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G000.Coordinates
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
def q11EdgeS004G000082P05U : Rat := ((146538836694378066853 : Rat) / 106438902951250422500)
def q11EdgeS004G000082P05LogArgument : Rat := ((24850255756406837866523505942509337323609 : Rat) / 11329240061465705900749556306428506250000)
def q11EdgeS004G000082P05AtanArgument : Rat := ((146538836694378066853 : Rat) / 58108735115000000000)
theorem q11EdgeS004G000082P05U_exact : q11EdgeS004G000082X - pinnedEdge 5 = q11EdgeS004G000082P05U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (28 : Int) * 212877805902500845000) * (106438902951250422500 : Int) = (146538836694378066853 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 5) = N3.frac (146538836694378066853) (106438902951250422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P05U = N3.frac (146538836694378066853) (106438902951250422500) := rfl
  have hInt9 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (146538836694378066853 : Int) * 106438902951250422500 = (146538836694378066853 : Int) * 106438902951250422500 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 5) = q11EdgeS004G000082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P05LogArgument_exact : q11EdgeS004G000082P05U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P05LogArgument := by
  have hBridge1 : q11EdgeS004G000082P05U = N3.frac (146538836694378066853) (106438902951250422500) := rfl
  have hInt2 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146538836694378066853 : Int) * (146538836694378066853 : Int) * (11329240061465705900749556306428506250000 : Int) = (21473630659741603803298505942509337323609 : Int) * 106438902951250422500 * 106438902951250422500 := rfl
  have hBridge6 : (q11EdgeS004G000082P05U * q11EdgeS004G000082P05U) = N3.frac (21473630659741603803298505942509337323609) (11329240061465705900749556306428506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05U ^ 2) = (q11EdgeS004G000082P05U * q11EdgeS004G000082P05U) := pow_two q11EdgeS004G000082P05U
  have hBridge8 : (q11EdgeS004G000082P05U ^ 2) = N3.frac (21473630659741603803298505942509337323609) (11329240061465705900749556306428506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((21473630659741603803298505942509337323609 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 11329240061465705900749556306428506250000) * (11329240061465705900749556306428506250000 : Int) = (24850255756406837866523505942509337323609 : Int) * 11329240061465705900749556306428506250000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P05U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (24850255756406837866523505942509337323609) (11329240061465705900749556306428506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P05LogArgument = N3.frac (24850255756406837866523505942509337323609) (11329240061465705900749556306428506250000) := rfl
  have hInt23 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24850255756406837866523505942509337323609 : Int) * 11329240061465705900749556306428506250000 = (24850255756406837866523505942509337323609 : Int) * 11329240061465705900749556306428506250000 := rfl
  have hBridge26 : ((q11EdgeS004G000082P05U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P05AtanArgument_exact : q11EdgeS004G000082P05U / q11EdgeS004G000082Y = q11EdgeS004G000082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P05U = N3.frac (146538836694378066853) (106438902951250422500) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (146538836694378066853 : Int) * 42575561180500169 * (58108735115000000000 : Int) = (146538836694378066853 : Int) * 106438902951250422500 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P05U / q11EdgeS004G000082Y) = N3.frac (146538836694378066853) (58108735115000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P05AtanArgument = N3.frac (146538836694378066853) (58108735115000000000) := rfl
  have hInt10 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (146538836694378066853 : Int) * 58108735115000000000 = (146538836694378066853 : Int) * 58108735115000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P05U / q11EdgeS004G000082Y) = q11EdgeS004G000082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P05LogK : Int := 1
def q11EdgeS004G000082P05LogDown : Rat := ((602934199671 : Rat) / 549755813888)
def q11EdgeS004G000082P05LogUp : Rat := ((1205868399343 : Rat) / 1099511627776)
def q11EdgeS004G000082P05LogY : Rat := ((53178385783 : Rat) / 1152690013559)
theorem q11EdgeS004G000082P05LogK_exact : logRed q11EdgeS004G000082P05LogArgument = q11EdgeS004G000082P05LogK := by
  have hBridge1 : q11EdgeS004G000082P05LogArgument = N3.frac (24850255756406837866523505942509337323609) (11329240061465705900749556306428506250000) := rfl
  have hInt2 : (11329240061465705900749556306428506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (535271514398572196766158704201013353289 : Int) * 24850255756406837866523505942509337323609 + (-1174097641126587840274182202656604394022 : Int) * 11329240061465705900749556306428506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P05LogArgument.num = (24850255756406837866523505942509337323609 : Int) ∧ q11EdgeS004G000082P05LogArgument.den = (11329240061465705900749556306428506250000 : Nat) := N3.canonical hInt2 (535271514398572196766158704201013353289) (-1174097641126587840274182202656604394022) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 24850255756406837866523505942509337323609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24850255756406837866523505942509337323609 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24850255756406837866523505942509337323609 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11329240061465705900749556306428506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11329240061465705900749556306428506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11329240061465705900749556306428506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22658480122931411801499112612857012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24850255756406837866523505942509337323609 : Int) * 1 * (22658480122931411801499112612857012500000 : Int) = (24850255756406837866523505942509337323609 : Int) * 11329240061465705900749556306428506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P05LogArgument / pow2z (1 : Int)) = N3.frac (24850255756406837866523505942509337323609) (22658480122931411801499112612857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (22658480122931411801499112612857012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22658480122931411801499112612857012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24850255756406837866523505942509337323609 : Int) * 3 ≤ (4 : Int) * 22658480122931411801499112612857012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16083153222505133606425932623900038029173 rfl
  have hBridge42 : (q11EdgeS004G000082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (22658480122931411801499112612857012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22658480122931411801499112612857012499999 rfl
  have hInt45 : (2 : Int) * 22658480122931411801499112612857012500000 ≤ (24850255756406837866523505942509337323609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29233807023357689996572292601813986970827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G000082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24850255756406837866523505942509337323609 : Int) - (Nat.log2 11329240061465705900749556306428506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G000082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G000082P05LogDown_exact : rdn (q11EdgeS004G000082P05LogArgument / pow2z q11EdgeS004G000082P05LogK) = q11EdgeS004G000082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogArgument = N3.frac (24850255756406837866523505942509337323609) (11329240061465705900749556306428506250000) := rfl
  have hInt10 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22658480122931411801499112612857012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24850255756406837866523505942509337323609 : Int) * 1 * (22658480122931411801499112612857012500000 : Int) = (24850255756406837866523505942509337323609 : Int) * 11329240061465705900749556306428506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P05LogArgument / pow2z q11EdgeS004G000082P05LogK) = N3.frac (24850255756406837866523505942509337323609) (22658480122931411801499112612857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (22658480122931411801499112612857012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1205868399342 : Int) * 22658480122931411801499112612857012500000 ≤ (24850255756406837866523505942509337323609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14971505592191474515561561865317089963584 rfl
  have hInt18 : (24850255756406837866523505942509337323609 : Int) * 1099511627776 < ((1205868399342 : Int)+1) * 22658480122931411801499112612857012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7686974530739937285937550747539922536415 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P05LogArgument / pow2z q11EdgeS004G000082P05LogK)) = N3.frac (1205868399342) 1099511627776 := root129_rdn_cert (1205868399342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P05LogDown = N3.frac (602934199671) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205868399342 : Int) * 549755813888 = (602934199671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P05LogArgument / pow2z q11EdgeS004G000082P05LogK)) = q11EdgeS004G000082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P05LogUp_exact : rup (q11EdgeS004G000082P05LogArgument / pow2z q11EdgeS004G000082P05LogK) = q11EdgeS004G000082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogArgument = N3.frac (24850255756406837866523505942509337323609) (11329240061465705900749556306428506250000) := rfl
  have hInt10 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22658480122931411801499112612857012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24850255756406837866523505942509337323609 : Int) * 1 * (22658480122931411801499112612857012500000 : Int) = (24850255756406837866523505942509337323609 : Int) * 11329240061465705900749556306428506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P05LogArgument / pow2z q11EdgeS004G000082P05LogK) = N3.frac (24850255756406837866523505942509337323609) (22658480122931411801499112612857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (22658480122931411801499112612857012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1205868399343 : Int)-1) * 22658480122931411801499112612857012500000 < (24850255756406837866523505942509337323609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14971505592191474515561561865317089963583 rfl
  have hInt18 : (24850255756406837866523505942509337323609 : Int) * 1099511627776 ≤ (1205868399343 : Int) * 22658480122931411801499112612857012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7686974530739937285937550747539922536416 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P05LogArgument / pow2z q11EdgeS004G000082P05LogK)) = N3.frac (1205868399343) 1099511627776 := root129_rup_cert (1205868399343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P05LogUp = N3.frac (1205868399343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205868399343 : Int) * 1099511627776 = (1205868399343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P05LogArgument / pow2z q11EdgeS004G000082P05LogK)) = q11EdgeS004G000082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P05LogY_exact : logCoordinate q11EdgeS004G000082P05LogDown = q11EdgeS004G000082P05LogY := by
  have hBridge1 : q11EdgeS004G000082P05LogDown = N3.frac (602934199671) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((602934199671 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (53178385783 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P05LogDown - (1 : Rat)) = N3.frac (53178385783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((602934199671 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1152690013559 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P05LogDown + (1 : Rat)) = N3.frac (1152690013559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53178385783 : Int) * 549755813888 * (1152690013559 : Int) = (53178385783 : Int) * 549755813888 * (1152690013559 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P05LogDown - (1 : Rat)) / (q11EdgeS004G000082P05LogDown + (1 : Rat))) = N3.frac (53178385783) (1152690013559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P05LogDown = ((q11EdgeS004G000082P05LogDown - (1 : Rat)) / (q11EdgeS004G000082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P05LogDown = N3.frac (53178385783) (1152690013559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt23 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53178385783 : Int) * 1152690013559 = (53178385783 : Int) * 1152690013559 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P05LogDown = q11EdgeS004G000082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P05LogH0 : Rat := ((2051345917833267358062127388816903088661924722754533387741811753262841431272781757197548742182594725440577974744905061021044 : Rat) / 2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495)
def q11EdgeS004G000082P05LogH1 : Rat := ((514919430252016254609448151947775173900105744859304667003547122376493394912993007271850659487723141 : Rat) / 1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895)
def q11EdgeS004G000082P05LogH2 : Rat := ((232579380661195928094164796025934070568158259916021827283757012372304276384 : Rat) / 1161128761188406489899390163636663432907003835913385049470638528258538807295)
def q11EdgeS004G000082P05LogH3 : Rat := ((25009606580734685462029009630235379582287365279865 : Rat) / 174777417155061598614347259929973960925674992252739)
def q11EdgeS004G000082P05LogH4 : Rat := ((14641088407375493831019092 : Rat) / 131540732468506112780801619)
def q11EdgeS004G000082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P05LogP1 : Rat := ((2827940714485576523089 : Rat) / 1328694267358647603846481)
def q11EdgeS004G000082P05LogP2 : Rat := ((7997248684645193035047672850867202150101921 : Rat) / 1765428456111733319336841009393676372986616083361)
def q11EdgeS004G000082P05LogP3 : Rat := ((22615745159174364238768634441475499469826398084023389886159753969 : Rat) / 2345714669067487858382606391185178652337381486693707170647754602542502641)
def q11EdgeS004G000082P05LogP4 : Rat := ((63955986524059270157338209220194548915007614141319302435435482298231094720670687890241 : Rat) / 3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321)
def q11EdgeS004G000082P05LogP5 : Rat := ((180863738226478076194141546771197581489806268716539139677950491879355614343331957620688783455975121634274449 : Rat) / 4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401)
def q11EdgeS004G000082P05LogP6 : Rat := ((511471929104718689658699331869441757265634519104391430929382550015958640930245645843495089351075629604560557042271436398611252961 : Rat) / 5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881)
theorem q11EdgeS004G000082P05LogH6_exact : hsum (q11EdgeS004G000082P05LogY ^ 2) 6 0 = q11EdgeS004G000082P05LogH6 := by
  have hBridge1 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt2 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge6 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge8 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P05LogH5_exact : hsum (q11EdgeS004G000082P05LogY ^ 2) 5 1 = q11EdgeS004G000082P05LogH5 := by
  have hBridge1 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt2 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge6 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge8 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2827940714485576523089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1328694267358647603846481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH6)) = q11EdgeS004G000082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 5 0 q11EdgeS004G000082P05LogH6 q11EdgeS004G000082P05LogH5 q11EdgeS004G000082P05LogH6_exact hBridge32
theorem q11EdgeS004G000082P05LogH4_exact : hsum (q11EdgeS004G000082P05LogY ^ 2) 4 2 = q11EdgeS004G000082P05LogH4 := by
  have hBridge1 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt2 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge6 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge8 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogH4 = N3.frac (14641088407375493831019092) (131540732468506112780801619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14615636940945123642311291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2827940714485576523089 : Int) * (1 : Int) * (14615636940945123642311291 : Int) = (2827940714485576523089 : Int) * 1328694267358647603846481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH5) = N3.frac (2827940714485576523089) (14615636940945123642311291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14615636940945123642311291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131540732468506112780801619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14615636940945123642311291 + (2827940714485576523089 : Int) * 9) * (131540732468506112780801619 : Int) = (14641088407375493831019092 : Int) * 9 * 14615636940945123642311291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH5)) = N3.frac (14641088407375493831019092) (131540732468506112780801619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131540732468506112780801619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131540732468506112780801619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14641088407375493831019092 : Int) * 131540732468506112780801619 = (14641088407375493831019092 : Int) * 131540732468506112780801619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH5)) = q11EdgeS004G000082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 4 1 q11EdgeS004G000082P05LogH5 q11EdgeS004G000082P05LogH4 q11EdgeS004G000082P05LogH5_exact hBridge32
theorem q11EdgeS004G000082P05LogH3_exact : hsum (q11EdgeS004G000082P05LogY ^ 2) 3 3 = q11EdgeS004G000082P05LogH3 := by
  have hBridge1 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt2 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge6 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge8 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogH3 = N3.frac (25009606580734685462029009630235379582287365279865) (174777417155061598614347259929973960925674992252739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P05LogH4 = N3.frac (14641088407375493831019092) (131540732468506112780801619) := rfl
  have hInt19 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131540732468506112780801619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174777417155061598614347259929973960925674992252739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2827940714485576523089 : Int) * (14641088407375493831019092 : Int) * (174777417155061598614347259929973960925674992252739 : Int) = (41404130011599945693686783096242307190937815188 : Int) * 1328694267358647603846481 * 131540732468506112780801619 := rfl
  have hBridge23 : ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH4) = N3.frac (41404130011599945693686783096242307190937815188) (174777417155061598614347259929973960925674992252739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174777417155061598614347259929973960925674992252739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174777417155061598614347259929973960925674992252739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174777417155061598614347259929973960925674992252739 + (41404130011599945693686783096242307190937815188 : Int) * 7) * (174777417155061598614347259929973960925674992252739 : Int) = (25009606580734685462029009630235379582287365279865 : Int) * 7 * 174777417155061598614347259929973960925674992252739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH4)) = N3.frac (25009606580734685462029009630235379582287365279865) (174777417155061598614347259929973960925674992252739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174777417155061598614347259929973960925674992252739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174777417155061598614347259929973960925674992252739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25009606580734685462029009630235379582287365279865 : Int) * 174777417155061598614347259929973960925674992252739 = (25009606580734685462029009630235379582287365279865 : Int) * 174777417155061598614347259929973960925674992252739 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH4)) = q11EdgeS004G000082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 3 2 q11EdgeS004G000082P05LogH4 q11EdgeS004G000082P05LogH3 q11EdgeS004G000082P05LogH4_exact hBridge32
theorem q11EdgeS004G000082P05LogH2_exact : hsum (q11EdgeS004G000082P05LogY ^ 2) 2 4 = q11EdgeS004G000082P05LogH2 := by
  have hBridge1 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt2 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge6 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge8 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogH2 = N3.frac (232579380661195928094164796025934070568158259916021827283757012372304276384) (1161128761188406489899390163636663432907003835913385049470638528258538807295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P05LogH3 = N3.frac (25009606580734685462029009630235379582287365279865) (174777417155061598614347259929973960925674992252739) := rfl
  have hInt19 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174777417155061598614347259929973960925674992252739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232225752237681297979878032727332686581400767182677009894127705651707761459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2827940714485576523089 : Int) * (25009606580734685462029009630235379582287365279865 : Int) * (232225752237681297979878032727332686581400767182677009894127705651707761459 : Int) = (70725684702926022857352659720276797351498546668963477925861344119302985 : Int) * 1328694267358647603846481 * 174777417155061598614347259929973960925674992252739 := rfl
  have hBridge23 : ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH3) = N3.frac (70725684702926022857352659720276797351498546668963477925861344119302985) (232225752237681297979878032727332686581400767182677009894127705651707761459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232225752237681297979878032727332686581400767182677009894127705651707761459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1161128761188406489899390163636663432907003835913385049470638528258538807295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232225752237681297979878032727332686581400767182677009894127705651707761459 + (70725684702926022857352659720276797351498546668963477925861344119302985 : Int) * 5) * (1161128761188406489899390163636663432907003835913385049470638528258538807295 : Int) = (232579380661195928094164796025934070568158259916021827283757012372304276384 : Int) * 5 * 232225752237681297979878032727332686581400767182677009894127705651707761459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH3)) = N3.frac (232579380661195928094164796025934070568158259916021827283757012372304276384) (1161128761188406489899390163636663432907003835913385049470638528258538807295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1161128761188406489899390163636663432907003835913385049470638528258538807295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1161128761188406489899390163636663432907003835913385049470638528258538807295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232579380661195928094164796025934070568158259916021827283757012372304276384 : Int) * 1161128761188406489899390163636663432907003835913385049470638528258538807295 = (232579380661195928094164796025934070568158259916021827283757012372304276384 : Int) * 1161128761188406489899390163636663432907003835913385049470638528258538807295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH3)) = q11EdgeS004G000082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 2 3 q11EdgeS004G000082P05LogH3 q11EdgeS004G000082P05LogH2 q11EdgeS004G000082P05LogH3_exact hBridge32
theorem q11EdgeS004G000082P05LogH1_exact : hsum (q11EdgeS004G000082P05LogY ^ 2) 1 5 = q11EdgeS004G000082P05LogH1 := by
  have hBridge1 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt2 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge6 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge8 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogH1 = N3.frac (514919430252016254609448151947775173900105744859304667003547122376493394912993007271850659487723141) (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P05LogH2 = N3.frac (232579380661195928094164796025934070568158259916021827283757012372304276384) (1161128761188406489899390163636663432907003835913385049470638528258538807295) := rfl
  have hInt19 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1161128761188406489899390163636663432907003835913385049470638528258538807295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2827940714485576523089 : Int) * (232579380661195928094164796025934070568158259916021827283757012372304276384 : Int) * (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 : Int) = (657720699921635291992161577171813353883101805871943400932730722187720196255488164301708813430176 : Int) * 1328694267358647603846481 * 1161128761188406489899390163636663432907003835913385049470638528258538807295 := rfl
  have hBridge23 : ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH2) = N3.frac (657720699921635291992161577171813353883101805871943400932730722187720196255488164301708813430176) (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 + (657720699921635291992161577171813353883101805871943400932730722187720196255488164301708813430176 : Int) * 3) * (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 : Int) = (514919430252016254609448151947775173900105744859304667003547122376493394912993007271850659487723141 : Int) * 3 * 1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH2)) = N3.frac (514919430252016254609448151947775173900105744859304667003547122376493394912993007271850659487723141) (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (514919430252016254609448151947775173900105744859304667003547122376493394912993007271850659487723141 : Int) * 1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 = (514919430252016254609448151947775173900105744859304667003547122376493394912993007271850659487723141 : Int) * 1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH2)) = q11EdgeS004G000082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 1 4 q11EdgeS004G000082P05LogH2 q11EdgeS004G000082P05LogH1 q11EdgeS004G000082P05LogH2_exact hBridge32
theorem q11EdgeS004G000082P05LogH0_exact : hsum (q11EdgeS004G000082P05LogY ^ 2) 0 6 = q11EdgeS004G000082P05LogH0 := by
  have hBridge1 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt2 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge6 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge8 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P05LogH0 = N3.frac (2051345917833267358062127388816903088661924722754533387741811753262841431272781757197548742182594725440577974744905061021044) (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P05LogH1 = N3.frac (514919430252016254609448151947775173900105744859304667003547122376493394912993007271850659487723141) (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895) := rfl
  have hInt19 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2827940714485576523089 : Int) * (514919430252016254609448151947775173900105744859304667003547122376493394912993007271850659487723141 : Int) * (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 : Int) = (1456161621489392833612591493910339819222356436844409556947758985479759463740082266387189490234717990250362946687826102549 : Int) * 1328694267358647603846481 * 1542785128656283857952367971111810081638667929160298170807843174962917024150212557322646852022878895 := rfl
  have hBridge23 : ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH1) = N3.frac (1456161621489392833612591493910339819222356436844409556947758985479759463740082266387189490234717990250362946687826102549) (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 + (1456161621489392833612591493910339819222356436844409556947758985479759463740082266387189490234717990250362946687826102549 : Int) * 1) * (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 : Int) = (2051345917833267358062127388816903088661924722754533387741811753262841431272781757197548742182594725440577974744905061021044 : Int) * 1 * 2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH1)) = N3.frac (2051345917833267358062127388816903088661924722754533387741811753262841431272781757197548742182594725440577974744905061021044) (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2051345917833267358062127388816903088661924722754533387741811753262841431272781757197548742182594725440577974744905061021044 : Int) * 2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 = (2051345917833267358062127388816903088661924722754533387741811753262841431272781757197548742182594725440577974744905061021044 : Int) * 2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P05LogY ^ 2) * q11EdgeS004G000082P05LogH1)) = q11EdgeS004G000082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 0 5 q11EdgeS004G000082P05LogH1 q11EdgeS004G000082P05LogH0 q11EdgeS004G000082P05LogH1_exact hBridge32
theorem q11EdgeS004G000082P05LogP0_exact : (q11EdgeS004G000082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P05LogP0 := by
  have hBridge1 : q11EdgeS004G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P05LogP1_exact : (q11EdgeS004G000082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P05LogP1 := by
  have hBridge1 : q11EdgeS004G000082P05LogP1 = N3.frac (2827940714485576523089) (1328694267358647603846481) := rfl
  have hBridge2 : q11EdgeS004G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt4 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge8 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge10 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2827940714485576523089 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1 * 1328694267358647603846481 := rfl
  have hBridge15 : (q11EdgeS004G000082P05LogP0 * (q11EdgeS004G000082P05LogY ^ 2)) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2827940714485576523089 : Int) * 1328694267358647603846481 = (2827940714485576523089 : Int) * 1328694267358647603846481 := rfl
  have hBridge19 : (q11EdgeS004G000082P05LogP0 * (q11EdgeS004G000082P05LogY ^ 2)) = q11EdgeS004G000082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 0 q11EdgeS004G000082P05LogP0 q11EdgeS004G000082P05LogP1 q11EdgeS004G000082P05LogP0_exact hBridge19
theorem q11EdgeS004G000082P05LogP2_exact : (q11EdgeS004G000082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P05LogP2 := by
  have hBridge1 : q11EdgeS004G000082P05LogP2 = N3.frac (7997248684645193035047672850867202150101921) (1765428456111733319336841009393676372986616083361) := rfl
  have hBridge2 : q11EdgeS004G000082P05LogP1 = N3.frac (2827940714485576523089) (1328694267358647603846481) := rfl
  have hBridge3 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt4 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge8 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge10 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge9.trans hBridge8
  have hInt11 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1765428456111733319336841009393676372986616083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2827940714485576523089 : Int) * (2827940714485576523089 : Int) * (1765428456111733319336841009393676372986616083361 : Int) = (7997248684645193035047672850867202150101921 : Int) * 1328694267358647603846481 * 1328694267358647603846481 := rfl
  have hBridge15 : (q11EdgeS004G000082P05LogP1 * (q11EdgeS004G000082P05LogY ^ 2)) = N3.frac (7997248684645193035047672850867202150101921) (1765428456111733319336841009393676372986616083361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1765428456111733319336841009393676372986616083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1765428456111733319336841009393676372986616083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7997248684645193035047672850867202150101921 : Int) * 1765428456111733319336841009393676372986616083361 = (7997248684645193035047672850867202150101921 : Int) * 1765428456111733319336841009393676372986616083361 := rfl
  have hBridge19 : (q11EdgeS004G000082P05LogP1 * (q11EdgeS004G000082P05LogY ^ 2)) = q11EdgeS004G000082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 1 q11EdgeS004G000082P05LogP1 q11EdgeS004G000082P05LogP2 q11EdgeS004G000082P05LogP1_exact hBridge19
theorem q11EdgeS004G000082P05LogP3_exact : (q11EdgeS004G000082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P05LogP3 := by
  have hBridge1 : q11EdgeS004G000082P05LogP3 = N3.frac (22615745159174364238768634441475499469826398084023389886159753969) (2345714669067487858382606391185178652337381486693707170647754602542502641) := rfl
  have hBridge2 : q11EdgeS004G000082P05LogP2 = N3.frac (7997248684645193035047672850867202150101921) (1765428456111733319336841009393676372986616083361) := rfl
  have hBridge3 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt4 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge8 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge10 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge9.trans hBridge8
  have hInt11 : (1765428456111733319336841009393676372986616083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2345714669067487858382606391185178652337381486693707170647754602542502641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7997248684645193035047672850867202150101921 : Int) * (2827940714485576523089 : Int) * (2345714669067487858382606391185178652337381486693707170647754602542502641 : Int) = (22615745159174364238768634441475499469826398084023389886159753969 : Int) * 1765428456111733319336841009393676372986616083361 * 1328694267358647603846481 := rfl
  have hBridge15 : (q11EdgeS004G000082P05LogP2 * (q11EdgeS004G000082P05LogY ^ 2)) = N3.frac (22615745159174364238768634441475499469826398084023389886159753969) (2345714669067487858382606391185178652337381486693707170647754602542502641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2345714669067487858382606391185178652337381486693707170647754602542502641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2345714669067487858382606391185178652337381486693707170647754602542502641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22615745159174364238768634441475499469826398084023389886159753969 : Int) * 2345714669067487858382606391185178652337381486693707170647754602542502641 = (22615745159174364238768634441475499469826398084023389886159753969 : Int) * 2345714669067487858382606391185178652337381486693707170647754602542502641 := rfl
  have hBridge19 : (q11EdgeS004G000082P05LogP2 * (q11EdgeS004G000082P05LogY ^ 2)) = q11EdgeS004G000082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 2 q11EdgeS004G000082P05LogP2 q11EdgeS004G000082P05LogP3 q11EdgeS004G000082P05LogP2_exact hBridge19
theorem q11EdgeS004G000082P05LogP4_exact : (q11EdgeS004G000082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P05LogP4 := by
  have hBridge1 : q11EdgeS004G000082P05LogP4 = N3.frac (63955986524059270157338209220194548915007614141319302435435482298231094720670687890241) (3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321) := rfl
  have hBridge2 : q11EdgeS004G000082P05LogP3 = N3.frac (22615745159174364238768634441475499469826398084023389886159753969) (2345714669067487858382606391185178652337381486693707170647754602542502641) := rfl
  have hBridge3 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt4 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge8 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge10 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge9.trans hBridge8
  have hInt11 : (2345714669067487858382606391185178652337381486693707170647754602542502641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22615745159174364238768634441475499469826398084023389886159753969 : Int) * (2827940714485576523089 : Int) * (3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321 : Int) = (63955986524059270157338209220194548915007614141319302435435482298231094720670687890241 : Int) * 2345714669067487858382606391185178652337381486693707170647754602542502641 * 1328694267358647603846481 := rfl
  have hBridge15 : (q11EdgeS004G000082P05LogP3 * (q11EdgeS004G000082P05LogY ^ 2)) = N3.frac (63955986524059270157338209220194548915007614141319302435435482298231094720670687890241) (3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63955986524059270157338209220194548915007614141319302435435482298231094720670687890241 : Int) * 3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321 = (63955986524059270157338209220194548915007614141319302435435482298231094720670687890241 : Int) * 3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321 := rfl
  have hBridge19 : (q11EdgeS004G000082P05LogP3 * (q11EdgeS004G000082P05LogY ^ 2)) = q11EdgeS004G000082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 3 q11EdgeS004G000082P05LogP3 q11EdgeS004G000082P05LogP4 q11EdgeS004G000082P05LogP3_exact hBridge19
theorem q11EdgeS004G000082P05LogP5_exact : (q11EdgeS004G000082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P05LogP5 := by
  have hBridge1 : q11EdgeS004G000082P05LogP5 = N3.frac (180863738226478076194141546771197581489806268716539139677950491879355614343331957620688783455975121634274449) (4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401) := rfl
  have hBridge2 : q11EdgeS004G000082P05LogP4 = N3.frac (63955986524059270157338209220194548915007614141319302435435482298231094720670687890241) (3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321) := rfl
  have hBridge3 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt4 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge8 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge10 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge9.trans hBridge8
  have hInt11 : (3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63955986524059270157338209220194548915007614141319302435435482298231094720670687890241 : Int) * (2827940714485576523089 : Int) * (4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401 : Int) = (180863738226478076194141546771197581489806268716539139677950491879355614343331957620688783455975121634274449 : Int) * 3116737633649058298893672668912747639674076624566258930924935706995791967980227388530599701056321 * 1328694267358647603846481 := rfl
  have hBridge15 : (q11EdgeS004G000082P05LogP4 * (q11EdgeS004G000082P05LogY ^ 2)) = N3.frac (180863738226478076194141546771197581489806268716539139677950491879355614343331957620688783455975121634274449) (4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180863738226478076194141546771197581489806268716539139677950491879355614343331957620688783455975121634274449 : Int) * 4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401 = (180863738226478076194141546771197581489806268716539139677950491879355614343331957620688783455975121634274449 : Int) * 4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401 := rfl
  have hBridge19 : (q11EdgeS004G000082P05LogP4 * (q11EdgeS004G000082P05LogY ^ 2)) = q11EdgeS004G000082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 4 q11EdgeS004G000082P05LogP4 q11EdgeS004G000082P05LogP5 q11EdgeS004G000082P05LogP4_exact hBridge19
theorem q11EdgeS004G000082P05LogP6_exact : (q11EdgeS004G000082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P05LogP6 := by
  have hBridge1 : q11EdgeS004G000082P05LogP6 = N3.frac (511471929104718689658699331869441757265634519104391430929382550015958640930245645843495089351075629604560557042271436398611252961) (5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881) := rfl
  have hBridge2 : q11EdgeS004G000082P05LogP5 = N3.frac (180863738226478076194141546771197581489806268716539139677950491879355614343331957620688783455975121634274449) (4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401) := rfl
  have hBridge3 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hInt4 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge8 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge10 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge9.trans hBridge8
  have hInt11 : (4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (180863738226478076194141546771197581489806268716539139677950491879355614343331957620688783455975121634274449 : Int) * (2827940714485576523089 : Int) * (5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881 : Int) = (511471929104718689658699331869441757265634519104391430929382550015958640930245645843495089351075629604560557042271436398611252961 : Int) * 4141191426690460535815181408733318684530711851146846420575482816721942771331397323093255662004767691818843660198418656401 * 1328694267358647603846481 := rfl
  have hBridge15 : (q11EdgeS004G000082P05LogP5 * (q11EdgeS004G000082P05LogY ^ 2)) = N3.frac (511471929104718689658699331869441757265634519104391430929382550015958640930245645843495089351075629604560557042271436398611252961) (5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (511471929104718689658699331869441757265634519104391430929382550015958640930245645843495089351075629604560557042271436398611252961 : Int) * 5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881 = (511471929104718689658699331869441757265634519104391430929382550015958640930245645843495089351075629604560557042271436398611252961 : Int) * 5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881 := rfl
  have hBridge19 : (q11EdgeS004G000082P05LogP5 * (q11EdgeS004G000082P05LogY ^ 2)) = q11EdgeS004G000082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05LogY ^ 2) 5 q11EdgeS004G000082P05LogP5 q11EdgeS004G000082P05LogP6 q11EdgeS004G000082P05LogP5_exact hBridge19
def q11EdgeS004G000082P05LogPositive : QI := ⟨((863645542193 : Rat) / 1099511627776), ((863645542195 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P05LogPositive_exact : logPos q11EdgeS004G000082P05LogArgument q11EdgeS004G000082P05LogK = q11EdgeS004G000082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P05LogArgument q11EdgeS004G000082P05LogK q11EdgeS004G000082P05LogDown q11EdgeS004G000082P05LogUp q11EdgeS004G000082P05LogY q11EdgeS004G000082P05LogH0 q11EdgeS004G000082P05LogP6 q11EdgeS004G000082P05LogPositive
    q11EdgeS004G000082P05LogDown_exact q11EdgeS004G000082P05LogUp_exact q11EdgeS004G000082P05LogY_exact q11EdgeS004G000082P05LogH0_exact q11EdgeS004G000082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P05LogDown = N3.frac (602934199671) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082P05LogUp = N3.frac (1205868399343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082P05LogY = N3.frac (53178385783) (1152690013559) := rfl
  have hBridge7 : q11EdgeS004G000082P05LogH0 = N3.frac (2051345917833267358062127388816903088661924722754533387741811753262841431272781757197548742182594725440577974744905061021044) (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495) := rfl
  have hBridge8 : q11EdgeS004G000082P05LogP6 = N3.frac (511471929104718689658699331869441757265634519104391430929382550015958640930245645843495089351075629604560557042271436398611252961) (5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (602934199671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602934199670 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1152690013559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152690013558 rfl
  have hInt15 : (0 : Int) * 1152690013559 ≤ (53178385783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53178385783 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G000082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53178385783 : Int) * (2051345917833267358062127388816903088661924722754533387741811753262841431272781757197548742182594725440577974744905061021044 : Int) * (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 : Int) = (109087264592919711038409005564195712400188086169945894905487988614374990630979868991815883953732427737420020183477392348686233713417452 : Int) * 1152690013559 * 2049889756211777965228514797322992748842702366317688978184863994277361671809041674931161552692360007450327611798217234918495 := rfl
  have hBridge21 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0) = N3.frac (109087264592919711038409005564195712400188086169945894905487988614374990630979868991815883953732427737420020183477392348686233713417452) (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (109087264592919711038409005564195712400188086169945894905487988614374990630979868991815883953732427737420020183477392348686233713417452 : Int) * (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 : Int) = (218174529185839422076818011128391424800376172339891789810975977228749981261959737983631767907464855474840040366954784697372467426834904 : Int) * 1 * 2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) = N3.frac (218174529185839422076818011128391424800376172339891789810975977228749981261959737983631767907464855474840040366954784697372467426834904) (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6342535374547232000191381175119964982069512773089077459913196542083024195086923926512994989215908149333317722994212950677198012986147639052525294611577411479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53178385783 : Int) * (511471929104718689658699331869441757265634519104391430929382550015958640930245645843495089351075629604560557042271436398611252961 : Int) * (6342535374547232000191381175119964982069512773089077459913196542083024195086923926512994989215908149333317722994212950677198012986147639052525294611577411479 : Int) = (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463 : Int) * 1152690013559 * 5502377308678394079779503463541522456089677008535813532845865627554617591090287942915945112058409784880010627147063700726267508904116879491974881 := rfl
  have hBridge31 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) = N3.frac (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463) (6342535374547232000191381175119964982069512773089077459913196542083024195086923926512994989215908149333317722994212950677198012986147639052525294611577411479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1152690013559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53178385783 : Int) * (53178385783 : Int) * (1328694267358647603846481 : Int) = (2827940714485576523089 : Int) * 1152690013559 * 1152690013559 := rfl
  have hBridge36 : (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) = N3.frac (2827940714485576523089) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G000082P05LogY ^ 2) = (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogY) := pow_two q11EdgeS004G000082P05LogY
  have hBridge38 : (q11EdgeS004G000082P05LogY ^ 2) = N3.frac (2827940714485576523089) (1328694267358647603846481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1328694267358647603846481 - (2827940714485576523089 : Int) * 1) * (1328694267358647603846481 : Int) = (1325866326644162027323392 : Int) * 1 * 1328694267358647603846481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2)) = N3.frac (1325866326644162027323392) (1328694267358647603846481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6342535374547232000191381175119964982069512773089077459913196542083024195086923926512994989215908149333317722994212950677198012986147639052525294611577411479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1328694267358647603846481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6329036171262187882474819312198150548355476307371896470233421577837059146145507590316428847983715675081652407610062610330245840207139353081220947093726691328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1325866326644162027323392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463 : Int) * 1328694267358647603846481 * (6329036171262187882474819312198150548355476307371896470233421577837059146145507590316428847983715675081652407610062610330245840207139353081220947093726691328 : Int) = (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463 : Int) * 6342535374547232000191381175119964982069512773089077459913196542083024195086923926512994989215908149333317722994212950677198012986147639052525294611577411479 * (1325866326644162027323392 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))) = N3.frac (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463) (6329036171262187882474819312198150548355476307371896470233421577837059146145507590316428847983715675081652407610062610330245840207139353081220947093726691328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6329036171262187882474819312198150548355476307371896470233421577837059146145507590316428847983715675081652407610062610330245840207139353081220947093726691328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463 : Int) * (3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664 : Int) = (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463 : Int) * 1 * 6329036171262187882474819312198150548355476307371896470233421577837059146145507590316428847983715675081652407610062610330245840207139353081220947093726691328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2)))) = N3.frac (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463) (3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G000082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G000082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G000082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1205868399343 : Int) * 549755813888 - (602934199671 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G000082P05LogUp - q11EdgeS004G000082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1205868399342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (602934199671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1205868399342 : Int) = (1 : Int) * 1099511627776 * (602934199671 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G000082P05LogUp - q11EdgeS004G000082P05LogDown) / q11EdgeS004G000082P05LogDown) = N3.frac (1) (1205868399342) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((218174529185839422076818011128391424800376172339891789810975977228749981261959737983631767907464855474840040366954784697372467426834904 : Int) * 3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664 - (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463 : Int) * 2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705) * (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) = (48211710263158067646395302979084892219309921884325190437685020708386644248468255867430736197196795630042887438052084515059579218272589221121404215013489724333 : Int) * 2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 * 3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) = N3.frac (48211710263158067646395302979084892219309921884325190437685020708386644248468255867430736197196795630042887438052084515059579218272589221121404215013489724333) (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G000082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((48211710263158067646395302979084892219309921884325190437685020708386644248468255867430736197196795630042887438052084515059579218272589221121404215013489724333 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560) * (49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 : Int) = (39113557856499914594230358028793435955578895474476368822844182104182661684509567662973648931495582402424743286207029048224259650095211044924703292051352904287143641902094877 : Int) * 522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) + ((q11EdgeS004G000082P05LogK : Rat) * L2.lo)) = N3.frac (39113557856499914594230358028793435955578895474476368822844182104182661684509567662973648931495582402424743286207029048224259650095211044924703292051352904287143641902094877) (49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((218174529185839422076818011128391424800376172339891789810975977228749981261959737983631767907464855474840040366954784697372467426834904 : Int) * 3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664 + (27199251563105956284360565672157520356721355665215011163402103474736941413960976947621372302577554957120937038579287883406897375405059053463 : Int) * 2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705) * (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) = (48211710263158076622148318804050466058296593696306908155732390229340328171162402530621402804319188345095747288645220364968801949437590745397538098682977367123 : Int) * 2362887450882209547214754152259672648565953272188938293165455732772142923884311156335196680564575949943627475862679112890227489809873705 * 3164518085631093941237409656099075274177738153685948235116710788918529573072753795158214423991857837540826203805031305165122920103569676540610473546863345664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) = N3.frac (48211710263158076622148318804050466058296593696306908155732390229340328171162402530621402804319188345095747288645220364968801949437590745397538098682977367123) (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1205868399342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((48211710263158076622148318804050466058296593696306908155732390229340328171162402530621402804319188345095747288645220364968801949437590745397538098682977367123 : Int) * 1205868399342 + (1 : Int) * 522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560) * (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) = (48211710263591080326710149048466736435795708300051184234798659084896923059234597486479362642354286497917192089546170255206124026314639027284837547039899038803 : Int) * 522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 * 1205868399342 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) + ((q11EdgeS004G000082P05LogUp - q11EdgeS004G000082P05LogDown) / q11EdgeS004G000082P05LogDown)) = N3.frac (48211710263591080326710149048466736435795708300051184234798659084896923059234597486479362642354286497917192089546170255206124026314639027284837547039899038803) (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G000082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((48211710263591080326710149048466736435795708300051184234798659084896923059234597486479362642354286497917192089546170255206124026314639027284837547039899038803 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560) * (49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 : Int) = (39113557856541209901469603591681674358593074609701888119237859355222973523571361839000964436019288385021656626914115829090957069421028150362523594427479986263004307045606883 : Int) * 522145484129130500304172593256347420239326795358181458794257280171557379557004376201105379958656543194236323627830165352245281817088996629200728135232452034560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) + ((q11EdgeS004G000082P05LogUp - q11EdgeS004G000082P05LogDown) / q11EdgeS004G000082P05LogDown)) + ((q11EdgeS004G000082P05LogK : Rat) * L2.hi)) = N3.frac (39113557856541209901469603591681674358593074609701888119237859355222973523571361839000964436019288385021656626914115829090957069421028150362523594427479986263004307045606883) (49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (863645542193 : Int) * 49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 ≤ (39113557856499914594230358028793435955578895474476368822844182104182661684509567662973648931495582402424743286207029048224259650095211044924703292051352904287143641902094877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9444503388004440754948601977628421346505777276698986013042942688537200692464322832589375913484794049015928731315735291236424384170721303588189865557026617301179034660503552 rfl
  have hInt114 : (39113557856499914594230358028793435955578895474476368822844182104182661684509567662973648931495582402424743286207029048224259650095211044924703292051352904287143641902094877 : Int) * 1099511627776 < ((863645542193 : Int)+1) * 49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40351170376141458093029283579197924120043790456892232820332728714542535974883048860173512037284300722773271443762672506791117903378201867378981625611229382698820965339496447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) + ((q11EdgeS004G000082P05LogK : Rat) * L2.lo))) = N3.frac (863645542193) 1099511627776 := root129_rdn_cert (863645542193 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((863645542195 : Int)-1) * 49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 < (39113557856541209901469603591681674358593074609701888119237859355222973523571361839000964436019288385021656626914115829090957069421028150362523594427479986263004307045606883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5053500105991467428403098884076881660222951975818047985381530846934919159987298558209144467877414191285797805871619085396488197824219951577026880304320887814129397119582207 rfl
  have hInt118 : (39113557856541209901469603591681674358593074609701888119237859355222973523571361839000964436019288385021656626914115829090957069421028150362523594427479986263004307045606883 : Int) * 1099511627776 ≤ (863645542195 : Int) * 49795673764145898847977885556826345466549567733591218833375671403079736667347371692762887950769094771789200175078407798027542287548923170967171491168256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44742173658154431419574786672749463806326615757773170847994140556144817507360073134553743482891680580503402369206788712631054089724703219390144610863935112185870602880417792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) + ((q11EdgeS004G000082P05LogUp - q11EdgeS004G000082P05LogDown) / q11EdgeS004G000082P05LogDown)) + ((q11EdgeS004G000082P05LogK : Rat) * L2.hi))) = N3.frac (863645542195) 1099511627776 := root129_rup_cert (863645542195 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G000082P05LogPositive.lo = N3.frac (863645542193) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G000082P05LogPositive.hi = N3.frac (863645542195) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (863645542193 : Int) * 1099511627776 = (863645542193 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) + ((q11EdgeS004G000082P05LogK : Rat) * L2.lo))) = q11EdgeS004G000082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (863645542195 : Int) * 1099511627776 = (863645542195 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P05LogY * q11EdgeS004G000082P05LogP6) / ((1 : Rat) - (q11EdgeS004G000082P05LogY ^ 2))))) + ((q11EdgeS004G000082P05LogUp - q11EdgeS004G000082P05LogDown) / q11EdgeS004G000082P05LogDown)) + ((q11EdgeS004G000082P05LogK : Rat) * L2.hi))) = q11EdgeS004G000082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G000082P05LogValue : QI := ⟨((863645542193 : Rat) / 1099511627776), ((863645542195 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P05LogValue_exact : logI q11EdgeS004G000082P05LogArgument = q11EdgeS004G000082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P05LogArgument q11EdgeS004G000082P05LogK q11EdgeS004G000082P05LogPositive q11EdgeS004G000082P05LogValue q11EdgeS004G000082P05LogK_exact q11EdgeS004G000082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P05LogArgument = N3.frac (24850255756406837866523505942509337323609) (11329240061465705900749556306428506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11329240061465705900749556306428506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11329240061465705900749556306428506249999 rfl
  have hInt7 : (0 : Int) * 11329240061465705900749556306428506250000 < (24850255756406837866523505942509337323609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24850255756406837866523505942509337323608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P05LogPositive.lo = N3.frac (863645542193) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082P05LogPositive.hi = N3.frac (863645542195) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G000082P05LogValue.lo = N3.frac (863645542193) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082P05LogValue.hi = N3.frac (863645542195) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (863645542193 : Int) * 1099511627776 = (863645542193 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082P05LogPositive.lo = q11EdgeS004G000082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (863645542195 : Int) * 1099511627776 = (863645542195 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G000082P05LogPositive.hi = q11EdgeS004G000082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P05AtanMagnitude : Rat := ((146538836694378066853 : Rat) / 58108735115000000000)
def q11EdgeS004G000082P05AtanReduced : Rat := ((58108735115000000000 : Rat) / 146538836694378066853)
def q11EdgeS004G000082P05AtanRatio : Rat := ((-30321366464378066853 : Rat) / 351186408503756133706)
def q11EdgeS004G000082P05AtanDown : Rat := ((-94931620901 : Rat) / 1099511627776)
def q11EdgeS004G000082P05AtanUp : Rat := ((-23732905225 : Rat) / 274877906944)
def q11EdgeS004G000082P05AtanIndex : Nat := 2
theorem q11EdgeS004G000082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P05AtanArgument = q11EdgeS004G000082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P05AtanArgument = N3.frac (146538836694378066853) (58108735115000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58108735115000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108735114999999999 rfl
  have hInt5 : (0 : Int) * 58108735115000000000 ≤ (146538836694378066853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146538836694378066853 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P05AtanMagnitude = N3.frac (146538836694378066853) (58108735115000000000) := rfl
  have hInt8 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (146538836694378066853 : Int) * 58108735115000000000 = (146538836694378066853 : Int) * 58108735115000000000 := rfl
  have hBridge11 : q11EdgeS004G000082P05AtanArgument = q11EdgeS004G000082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P05AtanMagnitude = q11EdgeS004G000082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P05AtanMagnitude = N3.frac (146538836694378066853) (58108735115000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58108735115000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108735114999999999 rfl
  have hInt5 : (1 : Int) * 58108735115000000000 < (146538836694378066853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88430101579378066852 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 58108735115000000000 * (146538836694378066853 : Int) = (58108735115000000000 : Int) * 1 * (146538836694378066853 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P05AtanMagnitude) = N3.frac (58108735115000000000) (146538836694378066853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P05AtanReduced = N3.frac (58108735115000000000) (146538836694378066853) := rfl
  have hInt14 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (58108735115000000000 : Int) * 146538836694378066853 = (58108735115000000000 : Int) * 146538836694378066853 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P05AtanMagnitude) = q11EdgeS004G000082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P05AtanIndex_exact : atIdx q11EdgeS004G000082P05AtanReduced = q11EdgeS004G000082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P05AtanReduced = N3.frac (58108735115000000000) (146538836694378066853) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (146538836694378066853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146538836694378066852 rfl
  have hInt12 : (1 : Int) * 146538836694378066853 ≤ (58108735115000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318331044225621933147 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (146538836694378066853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146538836694378066852 rfl
  have hInt24 : (3 : Int) * 146538836694378066853 ≤ (58108735115000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25253370836865799441 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (146538836694378066853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146538836694378066852 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (58108735115000000000 : Int) * 8 < (5 : Int) * 146538836694378066853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267824302551890334264 rfl
  have hBridge37 : q11EdgeS004G000082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G000082P05AtanIndex]
theorem q11EdgeS004G000082P05AtanRatio_exact : (q11EdgeS004G000082P05AtanReduced - (q11EdgeS004G000082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P05AtanReduced * ((q11EdgeS004G000082P05AtanIndex : Rat) / 4)) = q11EdgeS004G000082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P05AtanReduced = N3.frac (58108735115000000000) (146538836694378066853) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G000082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G000082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293077673388756133706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((58108735115000000000 : Int) * 2 - (1 : Int) * 146538836694378066853) * (293077673388756133706 : Int) = (-30321366464378066853 : Int) * 146538836694378066853 * 2 := rfl
  have hBridge16 : (q11EdgeS004G000082P05AtanReduced - ((q11EdgeS004G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-30321366464378066853) (293077673388756133706) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58108735115000000000 : Int) * (1 : Int) * (146538836694378066853 : Int) = (29054367557500000000 : Int) * 146538836694378066853 * 2 := rfl
  have hBridge22 : (q11EdgeS004G000082P05AtanReduced * ((q11EdgeS004G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (29054367557500000000) (146538836694378066853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 146538836694378066853 + (29054367557500000000 : Int) * 1) * (146538836694378066853 : Int) = (175593204251878066853 : Int) * 1 * 146538836694378066853 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P05AtanReduced * ((q11EdgeS004G000082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (175593204251878066853) (146538836694378066853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293077673388756133706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146538836694378066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351186408503756133706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175593204251878066853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-30321366464378066853 : Int) * 146538836694378066853 * (351186408503756133706 : Int) = (-30321366464378066853 : Int) * 293077673388756133706 * (175593204251878066853 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P05AtanReduced - ((q11EdgeS004G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P05AtanReduced * ((q11EdgeS004G000082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-30321366464378066853) (351186408503756133706) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P05AtanRatio = N3.frac (-30321366464378066853) (351186408503756133706) := rfl
  have hInt35 : (351186408503756133706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (351186408503756133706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-30321366464378066853 : Int) * 351186408503756133706 = (-30321366464378066853 : Int) * 351186408503756133706 := rfl
  have hBridge38 : ((q11EdgeS004G000082P05AtanReduced - ((q11EdgeS004G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P05AtanReduced * ((q11EdgeS004G000082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P05AtanDown_exact : rdn q11EdgeS004G000082P05AtanRatio = q11EdgeS004G000082P05AtanDown := by
  have hBridge1 : q11EdgeS004G000082P05AtanRatio = N3.frac (-30321366464378066853) (351186408503756133706) := rfl
  have hInt2 : 0 < (351186408503756133706 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-94931620901 : Int) * 351186408503756133706 ≤ (-30321366464378066853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21353714517280480178 rfl
  have hInt4 : (-30321366464378066853 : Int) * 1099511627776 < ((-94931620901 : Int)+1) * 351186408503756133706 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329832693986475653527 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P05AtanRatio) = N3.frac (-94931620901) 1099511627776 := root129_rdn_cert (-94931620901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94931620901 : Int) * 1099511627776 = (-94931620901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P05AtanRatio) = q11EdgeS004G000082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P05AtanUp_exact : rup q11EdgeS004G000082P05AtanRatio = q11EdgeS004G000082P05AtanUp := by
  have hBridge1 : q11EdgeS004G000082P05AtanRatio = N3.frac (-30321366464378066853) (351186408503756133706) := rfl
  have hInt2 : 0 < (351186408503756133706 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-94931620900 : Int)-1) * 351186408503756133706 < (-30321366464378066853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21353714517280480177 rfl
  have hInt4 : (-30321366464378066853 : Int) * 1099511627776 ≤ (-94931620900 : Int) * 351186408503756133706 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329832693986475653528 rfl
  have hBridge5 : (rup q11EdgeS004G000082P05AtanRatio) = N3.frac (-94931620900) 1099511627776 := root129_rup_cert (-94931620900 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P05AtanUp = N3.frac (-23732905225) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94931620900 : Int) * 274877906944 = (-23732905225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P05AtanRatio) = q11EdgeS004G000082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P05AtanH0 : Rat := ((8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G000082P05AtanH1 : Rat := ((2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G000082P05AtanH2 : Rat := ((1217942906131414561894424829316359314047263658223903428264089391142378578093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G000082P05AtanH3 : Rat := ((143854874909477030763413514215244584118908186432335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082P05AtanH4 : Rat := ((13217075901938900301301727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P05AtanP1 : Rat := ((9012012646891180051801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082P05AtanP2 : Rat := ((81216371947726573110181296035620033043343601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082P05AtanP3 : Rat := ((731922971127529938378661641914192985319075575323898528017421875401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082P05AtanP4 : Rat := ((6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082P05AtanP5 : Rat := ((59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082P05AtanP6 : Rat := ((535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082P05AtanH6_exact : hsum (-q11EdgeS004G000082P05AtanDown ^ 2) 6 0 = q11EdgeS004G000082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge8 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (-9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P05AtanH5_exact : hsum (-q11EdgeS004G000082P05AtanDown ^ 2) 5 1 = q11EdgeS004G000082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge8 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (-9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9012012646891180051801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH6)) = q11EdgeS004G000082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P05AtanDown ^ 2) 5 0 q11EdgeS004G000082P05AtanH6 q11EdgeS004G000082P05AtanH5 q11EdgeS004G000082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1abf913cbaf93417 : q11EdgeS004G000082P05AtanH4 = N3.frac (13217075901938900301301727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanH4_exact : hsum (-q11EdgeS004G000082P05AtanDown ^ 2) 4 2 = q11EdgeS004G000082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge8 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (-9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P05AtanH4 = N3.frac (13217075901938900301301727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1abf913cbaf93417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9012012646891180051801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9012012646891180051801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH5) = N3.frac (-9012012646891180051801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9012012646891180051801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217075901938900301301727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH5)) = N3.frac (13217075901938900301301727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13217075901938900301301727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217075901938900301301727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH5)) = q11EdgeS004G000082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P05AtanDown ^ 2) 4 1 q11EdgeS004G000082P05AtanH5 q11EdgeS004G000082P05AtanH4 q11EdgeS004G000082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_93cd7440fc09b198 : q11EdgeS004G000082P05AtanH3 = N3.frac (143854874909477030763413514215244584118908186432335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanH3_exact : hsum (-q11EdgeS004G000082P05AtanDown ^ 2) 3 3 = q11EdgeS004G000082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge8 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (-9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P05AtanH3 = N3.frac (143854874909477030763413514215244584118908186432335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93cd7440fc09b198
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P05AtanH4 = N3.frac (13217075901938900301301727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1abf913cbaf93417
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9012012646891180051801 : Int) * (13217075901938900301301727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-119112455183194019821612031952490689575590760327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH4) = N3.frac (-119112455183194019821612031952490689575590760327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-119112455183194019821612031952490689575590760327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143854874909477030763413514215244584118908186432335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH4)) = N3.frac (143854874909477030763413514215244584118908186432335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143854874909477030763413514215244584118908186432335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143854874909477030763413514215244584118908186432335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH4)) = q11EdgeS004G000082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P05AtanDown ^ 2) 3 2 q11EdgeS004G000082P05AtanH4 q11EdgeS004G000082P05AtanH3 q11EdgeS004G000082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b972a57c4b931710 : q11EdgeS004G000082P05AtanH2 = N3.frac (1217942906131414561894424829316359314047263658223903428264089391142378578093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanH2_exact : hsum (-q11EdgeS004G000082P05AtanDown ^ 2) 2 4 = q11EdgeS004G000082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge8 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (-9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P05AtanH2 = N3.frac (1217942906131414561894424829316359314047263658223903428264089391142378578093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b972a57c4b931710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P05AtanH3 = N3.frac (143854874909477030763413514215244584118908186432335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93cd7440fc09b198
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9012012646891180051801 : Int) * (143854874909477030763413514215244584118908186432335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1296421952001155701360067739696643484236536462180101942836741270681385335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH3) = N3.frac (-1296421952001155701360067739696643484236536462180101942836741270681385335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1296421952001155701360067739696643484236536462180101942836741270681385335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217942906131414561894424829316359314047263658223903428264089391142378578093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH3)) = N3.frac (1217942906131414561894424829316359314047263658223903428264089391142378578093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217942906131414561894424829316359314047263658223903428264089391142378578093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217942906131414561894424829316359314047263658223903428264089391142378578093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH3)) = q11EdgeS004G000082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P05AtanDown ^ 2) 2 3 q11EdgeS004G000082P05AtanH3 q11EdgeS004G000082P05AtanH2 q11EdgeS004G000082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8fdc4c63134ab044 : q11EdgeS004G000082P05AtanH1 = N3.frac (2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanH1_exact : hsum (-q11EdgeS004G000082P05AtanDown ^ 2) 1 5 = q11EdgeS004G000082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge8 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (-9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P05AtanH1 = N3.frac (2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8fdc4c63134ab044
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P05AtanH2 = N3.frac (1217942906131414561894424829316359314047263658223903428264089391142378578093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b972a57c4b931710
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9012012646891180051801 : Int) * (1217942906131414561894424829316359314047263658223903428264089391142378578093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10976116873247705391837960788477900912957079206519408848897010437506368803399974055869272463795493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH2) = N3.frac (-10976116873247705391837960788477900912957079206519408848897010437506368803399974055869272463795493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10976116873247705391837960788477900912957079206519408848897010437506368803399974055869272463795493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH2)) = N3.frac (2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH2)) = q11EdgeS004G000082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P05AtanDown ^ 2) 1 4 q11EdgeS004G000082P05AtanH2 q11EdgeS004G000082P05AtanH1 q11EdgeS004G000082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8438e7ba75b4265a : q11EdgeS004G000082P05AtanH0 = N3.frac (8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanH0_exact : hsum (-q11EdgeS004G000082P05AtanDown ^ 2) 0 6 = q11EdgeS004G000082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge8 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (-9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P05AtanH0 = N3.frac (8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8438e7ba75b4265a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P05AtanH1 = N3.frac (2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8fdc4c63134ab044
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9012012646891180051801 : Int) * (2456088909615403439774412109837354791453166644115414540439936046597157414473239861220651937947949787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-22134304315343184237337818165515456551563806058245545923945242517336678702221082952321413387802249415368451330820406916387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH1) = N3.frac (-22134304315343184237337818165515456551563806058245545923945242517336678702221082952321413387802249415368451330820406916387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-22134304315343184237337818165515456551563806058245545923945242517336678702221082952321413387802249415368451330820406916387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH1)) = N3.frac (8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P05AtanDown ^ 2)) * q11EdgeS004G000082P05AtanH1)) = q11EdgeS004G000082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P05AtanDown ^ 2) 0 5 q11EdgeS004G000082P05AtanH1 q11EdgeS004G000082P05AtanH0 q11EdgeS004G000082P05AtanH1_exact hBridge33
theorem q11EdgeS004G000082P05AtanP0_exact : (q11EdgeS004G000082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_caa8f42a9a96ed71 : q11EdgeS004G000082P05AtanP1 = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanP1_exact : (q11EdgeS004G000082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P05AtanP1 = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caa8f42a9a96ed71
  have hBridge2 : q11EdgeS004G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge10 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9012012646891180051801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P05AtanP0 * (q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9012012646891180051801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9012012646891180051801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P05AtanP0 * (q11EdgeS004G000082P05AtanDown ^ 2)) = q11EdgeS004G000082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05AtanDown ^ 2) 0 q11EdgeS004G000082P05AtanP0 q11EdgeS004G000082P05AtanP1 q11EdgeS004G000082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3c28dc35e99b28d8 : q11EdgeS004G000082P05AtanP2 = N3.frac (81216371947726573110181296035620033043343601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanP2_exact : (q11EdgeS004G000082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P05AtanP2 = N3.frac (81216371947726573110181296035620033043343601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c28dc35e99b28d8
  have hBridge2 : q11EdgeS004G000082P05AtanP1 = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caa8f42a9a96ed71
  have hBridge3 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge10 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9012012646891180051801 : Int) * (9012012646891180051801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (81216371947726573110181296035620033043343601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P05AtanP1 * (q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (81216371947726573110181296035620033043343601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81216371947726573110181296035620033043343601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (81216371947726573110181296035620033043343601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P05AtanP1 * (q11EdgeS004G000082P05AtanDown ^ 2)) = q11EdgeS004G000082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05AtanDown ^ 2) 1 q11EdgeS004G000082P05AtanP1 q11EdgeS004G000082P05AtanP2 q11EdgeS004G000082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3112fa47c9829212 : q11EdgeS004G000082P05AtanP3 = N3.frac (731922971127529938378661641914192985319075575323898528017421875401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanP3_exact : (q11EdgeS004G000082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P05AtanP3 = N3.frac (731922971127529938378661641914192985319075575323898528017421875401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3112fa47c9829212
  have hBridge2 : q11EdgeS004G000082P05AtanP2 = N3.frac (81216371947726573110181296035620033043343601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c28dc35e99b28d8
  have hBridge3 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge10 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81216371947726573110181296035620033043343601 : Int) * (9012012646891180051801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (731922971127529938378661641914192985319075575323898528017421875401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P05AtanP2 * (q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (731922971127529938378661641914192985319075575323898528017421875401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (731922971127529938378661641914192985319075575323898528017421875401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (731922971127529938378661641914192985319075575323898528017421875401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P05AtanP2 * (q11EdgeS004G000082P05AtanDown ^ 2)) = q11EdgeS004G000082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05AtanDown ^ 2) 2 q11EdgeS004G000082P05AtanP2 q11EdgeS004G000082P05AtanP3 q11EdgeS004G000082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0925198c89c9df59 : q11EdgeS004G000082P05AtanP4 = N3.frac (6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanP4_exact : (q11EdgeS004G000082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P05AtanP4 = N3.frac (6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0925198c89c9df59
  have hBridge2 : q11EdgeS004G000082P05AtanP3 = N3.frac (731922971127529938378661641914192985319075575323898528017421875401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3112fa47c9829212
  have hBridge3 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge10 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (731922971127529938378661641914192985319075575323898528017421875401 : Int) * (9012012646891180051801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P05AtanP3 * (q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P05AtanP3 * (q11EdgeS004G000082P05AtanDown ^ 2)) = q11EdgeS004G000082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05AtanDown ^ 2) 3 q11EdgeS004G000082P05AtanP3 q11EdgeS004G000082P05AtanP4 q11EdgeS004G000082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_045df8e359a90ba9 : q11EdgeS004G000082P05AtanP5 = N3.frac (59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanP5_exact : (q11EdgeS004G000082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P05AtanP5 = N3.frac (59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_045df8e359a90ba9
  have hBridge2 : q11EdgeS004G000082P05AtanP4 = N3.frac (6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0925198c89c9df59
  have hBridge3 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge10 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6596099072351467834735873411347304850574143647302463684244377016982681997796333747647201 : Int) * (9012012646891180051801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P05AtanP4 * (q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P05AtanP4 * (q11EdgeS004G000082P05AtanDown ^ 2)) = q11EdgeS004G000082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05AtanDown ^ 2) 4 q11EdgeS004G000082P05AtanP4 q11EdgeS004G000082P05AtanP5 q11EdgeS004G000082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08aa135a094f4b2e : q11EdgeS004G000082P05AtanP6 = N3.frac (535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanP6_exact : (q11EdgeS004G000082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P05AtanP6 = N3.frac (535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08aa135a094f4b2e
  have hBridge2 : q11EdgeS004G000082P05AtanP5 = N3.frac (59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_045df8e359a90ba9
  have hBridge3 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94931620901 : Int) * (-94931620901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9012012646891180051801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P05AtanDown ^ 2) = (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanDown) := pow_two q11EdgeS004G000082P05AtanDown
  have hBridge10 : (q11EdgeS004G000082P05AtanDown ^ 2) = N3.frac (9012012646891180051801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59444128260178608996284638404755372185268792628046770409560301291479512144674704265749195035579963049052659001 : Int) * (9012012646891180051801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P05AtanP5 * (q11EdgeS004G000082P05AtanDown ^ 2)) = N3.frac (535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P05AtanP5 * (q11EdgeS004G000082P05AtanDown ^ 2)) = q11EdgeS004G000082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P05AtanDown ^ 2) 5 q11EdgeS004G000082P05AtanP5 q11EdgeS004G000082P05AtanP6 q11EdgeS004G000082P05AtanP5_exact hBridge19
def q11EdgeS004G000082P05AtanSeries : QI := ⟨((-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233 : Rat) / (3465 * 2 ^ 520)), ((-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G000082P05AtanShifted : QI := ⟨((428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151 : Rat) / (330448150634765625 * 2 ^ 520)), ((85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS004G000082P05AtanPositive : QI := ⟨((270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627 : Rat) / (66089630126953125 * 2 ^ 520)), ((1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G000082P05AtanValue : QI := ⟨((1312019668063 : Rat) / 1099511627776), ((1312019668065 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec16522cc40444cd : q11EdgeS004G000082P05AtanSeries.lo = N3.frac (-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f7360ed5da8c7d2 : q11EdgeS004G000082P05AtanSeries.hi = N3.frac (-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanSeries_exact : atser q11EdgeS004G000082P05AtanRatio = q11EdgeS004G000082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P05AtanRatio q11EdgeS004G000082P05AtanDown q11EdgeS004G000082P05AtanUp q11EdgeS004G000082P05AtanH0 q11EdgeS004G000082P05AtanP6 q11EdgeS004G000082P05AtanSeries
    q11EdgeS004G000082P05AtanDown_exact q11EdgeS004G000082P05AtanUp_exact q11EdgeS004G000082P05AtanH0_exact q11EdgeS004G000082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P05AtanDown = N3.frac (-94931620901) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P05AtanUp = N3.frac (-23732905225) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G000082P05AtanH0 = N3.frac (8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8438e7ba75b4265a
  have hBridge7 : q11EdgeS004G000082P05AtanP6 = N3.frac (535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08aa135a094f4b2e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-94931620901 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94931620900 rfl
  have hBridge11 : q11EdgeS004G000082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-94931620901 : Int) * (8925361523255795078920422112824920688000866766095013926034289427896007331586133656439399735727875336510036039554749657631453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-847299036530091033683414888361592820938690383398341702172602818295935942053651443301422073192118246743758545688858935332228637769799153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanH0) = N3.frac (-847299036530091033683414888361592820938690383398341702172602818295935942053651443301422073192118246743758545688858935332228637769799153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G000082P05AtanDown) = N3.frac (94931620901) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-94931620901) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (94931620901 : Int) * (535711235664151023795377789090013749340169460661909946393787482317426198788292895232263301878811770244157484745070141198487968910801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (50855935936475455946953834469968719017238606130654067561656265332917144849415686687140930118173880017155070551960689272909401659049634416251701 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G000082P05AtanDown) * q11EdgeS004G000082P05AtanP6) = N3.frac (50855935936475455946953834469968719017238606130654067561656265332917144849415686687140930118173880017155070551960689272909401659049634416251701) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (50855935936475455946953834469968719017238606130654067561656265332917144849415686687140930118173880017155070551960689272909401659049634416251701 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3911995072036573534381064189997593770556815856204159043204328102532088065339668206703148470628760001319620811689283790223800127619202647403977 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G000082P05AtanDown) * q11EdgeS004G000082P05AtanP6) / (13 : Rat)) = N3.frac (3911995072036573534381064189997593770556815856204159043204328102532088065339668206703148470628760001319620811689283790223800127619202647403977) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-847299036530091033683414888361592820938690383398341702172602818295935942053651443301422073192118246743758545688858935332228637769799153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (3911995072036573534381064189997593770556815856204159043204328102532088065339668206703148470628760001319620811689283790223800127619202647403977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanH0) - (((-q11EdgeS004G000082P05AtanDown) * q11EdgeS004G000082P05AtanP6) / (13 : Rat))) = N3.frac (-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-847299036530091033683414888361592820938690383398341702172602818295935942053651443301422073192118246743758545688858935332228637769799153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (3911995072036573534381064189997593770556815856204159043204328102532088065339668206703148470628760001319620811689283790223800127619202647403977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1024321682195812373529182246500352574945815479936362613082992887621846065634615002782855851844063512876355869596709934690575102828918399767357852522842053888623 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanH0) + (((-q11EdgeS004G000082P05AtanDown) * q11EdgeS004G000082P05AtanP6) / (13 : Rat))) = N3.frac (-1024321682195812373529182246500352574945815479936362613082992887621846065634615002782855851844063512876355869596709934690575102828918399767357852522842053888623) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23732905225 : Int) * 1099511627776 - (-94931620901 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G000082P05AtanUp - q11EdgeS004G000082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1024321682195812373529182246500352574945815479936362613082992887621846065634615002782855851844063512876355869596709934690575102828918399767357852522842053888623 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanH0) + (((-q11EdgeS004G000082P05AtanDown) * q11EdgeS004G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P05AtanUp - q11EdgeS004G000082P05AtanDown)) = N3.frac (-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G000082P05AtanSeries.lo = N3.frac (-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec16522cc40444cd
  have hBridge53 : q11EdgeS004G000082P05AtanSeries.hi = N3.frac (-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f7360ed5da8c7d2
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanH0) - (((-q11EdgeS004G000082P05AtanDown) * q11EdgeS004G000082P05AtanP6) / (13 : Rat))) = q11EdgeS004G000082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G000082P05AtanDown * q11EdgeS004G000082P05AtanH0) + (((-q11EdgeS004G000082P05AtanDown) * q11EdgeS004G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P05AtanUp - q11EdgeS004G000082P05AtanDown)) = q11EdgeS004G000082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_30be5258bc4c5c59 : q11EdgeS004G000082P05AtanShifted.lo = N3.frac (428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b042af38bc886b3 : q11EdgeS004G000082P05AtanShifted.hi = N3.frac (85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanShifted_exact : atanS q11EdgeS004G000082P05AtanReduced = q11EdgeS004G000082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P05AtanReduced q11EdgeS004G000082P05AtanRatio q11EdgeS004G000082P05AtanIndex q11EdgeS004G000082P05AtanSeries q11EdgeS004G000082P05AtanShifted
    q11EdgeS004G000082P05AtanIndex_exact q11EdgeS004G000082P05AtanRatio_exact q11EdgeS004G000082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P05AtanSeries.lo = N3.frac (-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec16522cc40444cd
  have hBridge9 : q11EdgeS004G000082P05AtanSeries.hi = N3.frac (-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f7360ed5da8c7d2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1024321682195839483655031459954945835720652163261192571816876382444015471628365550153148655744735965695257326903519079662800109565584650702242253597188563449233 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G000082P05AtanSeries.lo) = N3.frac (428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1024321682184995514802337333418615340544582158686943720518658762584119086769513089707845363970346652229240869916641134374239428880585672531629118614255758428783 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G000082P05AtanSeries.hi) = N3.frac (85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P05AtanShifted.lo = N3.frac (428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30be5258bc4c5c59
  have hBridge21 : q11EdgeS004G000082P05AtanShifted.hi = N3.frac (85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b042af38bc886b3
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G000082P05AtanSeries.lo) = q11EdgeS004G000082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G000082P05AtanSeries.hi) = q11EdgeS004G000082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0b5c66cff8cb6c6e : q11EdgeS004G000082P05AtanPositive.lo = N3.frac (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31f99b8e45bd1863 : q11EdgeS004G000082P05AtanPositive.hi = N3.frac (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P05AtanPositive_exact : atanP q11EdgeS004G000082P05AtanMagnitude = q11EdgeS004G000082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P05AtanMagnitude q11EdgeS004G000082P05AtanReduced q11EdgeS004G000082P05AtanShifted q11EdgeS004G000082P05AtanPositive
    q11EdgeS004G000082P05AtanReduced_exact q11EdgeS004G000082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P05AtanMagnitude = N3.frac (146538836694378066853) (58108735115000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58108735115000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108735114999999999 rfl
  have hInt7 : (1 : Int) * 58108735115000000000 < (146538836694378066853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88430101579378066852 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P05AtanShifted.lo = N3.frac (428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30be5258bc4c5c59
  have hBridge24 : q11EdgeS004G000082P05AtanShifted.hi = N3.frac (85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b042af38bc886b3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) - (85639205596540667881522811405012984197115587194268769083983286879145982915947311788625497510074187432500050610276326125921218159215025382370931754449590877150808568292074637 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P05AtanShifted.hi) = N3.frac (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (428196027981669177948207453356612965523381953256818873930283168278882431757258420173182128764777355717157350718663361729206039055001068497666040224127235038195517326474873151 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P05AtanShifted.lo) = N3.frac (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P05AtanPositive.lo = N3.frac (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b5c66cff8cb6c6e
  have hBridge46 : q11EdgeS004G000082P05AtanPositive.hi = N3.frac (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f99b8e45bd1863
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P05AtanShifted.hi) = q11EdgeS004G000082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P05AtanShifted.lo) = q11EdgeS004G000082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P05AtanValue_exact : atanI q11EdgeS004G000082P05AtanArgument = q11EdgeS004G000082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P05AtanArgument q11EdgeS004G000082P05AtanMagnitude q11EdgeS004G000082P05AtanPositive q11EdgeS004G000082P05AtanValue
    q11EdgeS004G000082P05AtanMagnitude_exact q11EdgeS004G000082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P05AtanArgument = N3.frac (146538836694378066853) (58108735115000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58108735115000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108735114999999999 rfl
  have hInt7 : (0 : Int) * 58108735115000000000 ≤ (146538836694378066853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146538836694378066853 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P05AtanPositive.lo = N3.frac (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b5c66cff8cb6c6e
  have hBridge10 : q11EdgeS004G000082P05AtanPositive.hi = N3.frac (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f99b8e45bd1863
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1312019668063 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81519633248114680544272451011706577122999985497461116384005089881418867521008817459223169677829088346261958409214706998717555874919709289878638286589935334929320960487063552 rfl
  have hInt13 : (270689609456697746425753629023685453601798763789299331806597979685048127148432713636122286300693310282679592866613721480390000540165468393122972429836792878902805581433248627 : Int) * 1099511627776 < ((1312019668063 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145326335879087951047641594978446044125613308293323273527187001927643204569835129194187447720356069744294488800825205922221200003710148448717028675353821465070679039512936447 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P05AtanPositive.lo) = N3.frac (1312019668063) 1099511627776 := root129_rdn_cert (1312019668063 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1312019668065 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 410440876455413310541964779972535537000014836093447775744883899510568401908267065764086263007015360553771665497402859949914806173253108646287871578327775123461545326295384063 rfl
  have hInt17 : (1353448047284522893593845898015059289260987652810775446053838496886857728312421509245783342091331231525076132100741505254613965622152398202826949594270430185537445096200337089 : Int) * 1099511627776 ≤ (1312019668065 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 723788969180599847417605449978227569243051632860474173811076559534741958545952667502966823983910429899010570552796704654778973219896180046690463231391008876538454673704615936 rfl
  have hBridge18 : (rup q11EdgeS004G000082P05AtanPositive.hi) = N3.frac (1312019668065) 1099511627776 := root129_rup_cert (1312019668065 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P05AtanValue.lo = N3.frac (1312019668063) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G000082P05AtanValue.hi = N3.frac (1312019668065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1312019668063 : Int) * 1099511627776 = (1312019668063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P05AtanPositive.lo) = q11EdgeS004G000082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1312019668065 : Int) * 1099511627776 = (1312019668065 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P05AtanPositive.hi) = q11EdgeS004G000082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P05 : EV := ⟨⟨((-25369653829 : Rat) / 137438953472), ((-202957230629 : Rat) / 1099511627776)⟩, ⟨((863645542193 : Rat) / 2199023255552), ((863645542195 : Rat) / 2199023255552)⟩, ⟨((1312019668063 : Rat) / 1099511627776), ((1312019668065 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G000082P05AtU_exact : edge q11EdgeS004G000082P05U q11EdgeS004G000082Y = q11EdgeS004G000082P05 := by
  refine q11Edge082_exact q11EdgeS004G000082P05U q11EdgeS004G000082Y q11EdgeS004G000082P05LogArgument q11EdgeS004G000082P05AtanArgument q11EdgeS004G000082P05LogValue q11EdgeS004G000082P05AtanValue q11EdgeS004G000082P05
    q11EdgeS004G000082P05LogArgument_exact q11EdgeS004G000082P05AtanArgument_exact q11EdgeS004G000082P05LogValue_exact q11EdgeS004G000082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P05U = N3.frac (146538836694378066853) (106438902951250422500) := rfl
  have hBridge5 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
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
  have hInt17 : 0 < (106438902951250422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106438902951250422499 rfl
  have hInt18 : (0 : Int) * 106438902951250422500 ≤ (146538836694378066853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146538836694378066853 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P05LogValue.lo = N3.frac (863645542193) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082P05LogValue.hi = N3.frac (863645542195) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (863645542193 : Int) * (2199023255552 : Int) = (863645542193 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.lo) = N3.frac (863645542193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (863645542195 : Int) * (2199023255552 : Int) = (863645542195 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.hi) = N3.frac (863645542195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P05AtanValue.lo = N3.frac (1312019668063) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G000082P05AtanValue.hi = N3.frac (1312019668065) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((863645542193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1335377713359 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1335377713359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (146538836694378066853 : Int) * (-1335377713359 : Int) * (234061622885242084835165470720000 : Int) = (-195684696663226505244801973189227 : Int) * 106438902951250422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.lo) - (1 : Rat))) = N3.frac (-195684696663226505244801973189227) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (1312019668063 : Int) * (365721285758190757554946048 : Int) = (238249385491072162913265625 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P05AtanValue.lo) = N3.frac (238249385491072162913265625) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-195684696663226505244801973189227 : Int) * 365721285758190757554946048 + (238249385491072162913265625 : Int) * 234061622885242084835165470720000) * (234061622885242084835165470720000 : Int) = (-43205089948940320980311973189227 : Int) * 234061622885242084835165470720000 * 365721285758190757554946048 := rfl
  have hBridge57 : ((q11EdgeS004G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P05AtanValue.lo)) = N3.frac (-43205089948940320980311973189227) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((863645542195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1335377713357 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1335377713357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (146538836694378066853 : Int) * (-1335377713357 : Int) * (234061622885242084835165470720000 : Int) = (-195684696662933427571413217055521 : Int) * 106438902951250422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.hi) - (1 : Rat))) = N3.frac (-195684696662933427571413217055521) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (1312019668065 : Int) * (365721285758190757554946048 : Int) = (238249385491435342507734375 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P05AtanValue.hi) = N3.frac (238249385491435342507734375) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-195684696662933427571413217055521 : Int) * 365721285758190757554946048 + (238249385491435342507734375 : Int) * 234061622885242084835165470720000) * (234061622885242084835165470720000 : Int) = (-43205089948414808366463217055521 : Int) * 234061622885242084835165470720000 * 365721285758190757554946048 := rfl
  have hBridge77 : ((q11EdgeS004G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P05AtanValue.hi)) = N3.frac (-43205089948414808366463217055521) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234061622885242084835165470720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-202957230632 : Int) * 234061622885242084835165470720000 ≤ (-43205089948940320980311973189227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52418033700446455212434257870848 rfl
  have hInt80 : (-43205089948940320980311973189227 : Int) * 1099511627776 < ((-202957230632 : Int)+1) * 234061622885242084835165470720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181643589184795629622731212849151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P05AtanValue.lo))) = N3.frac (-202957230632) 1099511627776 := root129_rdn_cert (-202957230632 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234061622885242084835165470720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-202957230629 : Int)-1) * 234061622885242084835165470720000 < (-43205089948414808366463217055521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162102017399628662386051675848703 rfl
  have hInt84 : (-43205089948414808366463217055521 : Int) * 1099511627776 ≤ (-202957230629 : Int) * 234061622885242084835165470720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71959605485613422449113794871296 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P05AtanValue.hi))) = N3.frac (-202957230629) 1099511627776 := root129_rup_cert (-202957230629 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P05.g.lo = N3.frac (-25369653829) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-202957230632 : Int) * 137438953472 = (-25369653829 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P05AtanValue.lo))) = q11EdgeS004G000082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P05.g.hi = N3.frac (-202957230629) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-202957230629 : Int) * 1099511627776 = (-202957230629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P05AtanValue.hi))) = q11EdgeS004G000082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P05.l.lo = N3.frac (863645542193) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (863645542193 : Int) * 2199023255552 = (863645542193 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.lo) = q11EdgeS004G000082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P05.l.hi = N3.frac (863645542195) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (863645542195 : Int) * 2199023255552 = (863645542195 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P05LogValue.hi) = q11EdgeS004G000082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P05.a.lo = N3.frac (1312019668063) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1312019668063 : Int) * 1099511627776 = (1312019668063 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G000082P05AtanValue.lo = q11EdgeS004G000082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P05.a.hi = N3.frac (1312019668065) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1312019668065 : Int) * 1099511627776 = (1312019668065 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G000082P05AtanValue.hi = q11EdgeS004G000082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P05_exact : edge (q11EdgeS004G000082X - pinnedEdge 5) q11EdgeS004G000082Y = q11EdgeS004G000082P05 := by
  rw [q11EdgeS004G000082P05U_exact]
  exact q11EdgeS004G000082P05AtU_exact

end Li2Lean.P0.Q11Data
end
