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
def q11EdgeS004G000082P01U : Rat := ((199758288170003278103 : Rat) / 106438902951250422500)
def q11EdgeS004G000082P01LogArgument : Rat := ((43279998789275305668612449893765959278609 : Rat) / 11329240061465705900749556306428506250000)
def q11EdgeS004G000082P01AtanArgument : Rat := ((199758288170003278103 : Rat) / 58108735115000000000)
theorem q11EdgeS004G000082P01U_exact : q11EdgeS004G000082X - pinnedEdge 1 = q11EdgeS004G000082P01U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (12 : Int) * 212877805902500845000) * (106438902951250422500 : Int) = (199758288170003278103 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 1) = N3.frac (199758288170003278103) (106438902951250422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P01U = N3.frac (199758288170003278103) (106438902951250422500) := rfl
  have hInt9 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199758288170003278103 : Int) * 106438902951250422500 = (199758288170003278103 : Int) * 106438902951250422500 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 1) = q11EdgeS004G000082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P01LogArgument_exact : q11EdgeS004G000082P01U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P01LogArgument := by
  have hBridge1 : q11EdgeS004G000082P01U = N3.frac (199758288170003278103) (106438902951250422500) := rfl
  have hInt2 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199758288170003278103 : Int) * (199758288170003278103 : Int) * (11329240061465705900749556306428506250000 : Int) = (39903373692610071605387449893765959278609 : Int) * 106438902951250422500 * 106438902951250422500 := rfl
  have hBridge6 : (q11EdgeS004G000082P01U * q11EdgeS004G000082P01U) = N3.frac (39903373692610071605387449893765959278609) (11329240061465705900749556306428506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01U ^ 2) = (q11EdgeS004G000082P01U * q11EdgeS004G000082P01U) := pow_two q11EdgeS004G000082P01U
  have hBridge8 : (q11EdgeS004G000082P01U ^ 2) = N3.frac (39903373692610071605387449893765959278609) (11329240061465705900749556306428506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((39903373692610071605387449893765959278609 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 11329240061465705900749556306428506250000) * (11329240061465705900749556306428506250000 : Int) = (43279998789275305668612449893765959278609 : Int) * 11329240061465705900749556306428506250000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P01U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (43279998789275305668612449893765959278609) (11329240061465705900749556306428506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P01LogArgument = N3.frac (43279998789275305668612449893765959278609) (11329240061465705900749556306428506250000) := rfl
  have hInt23 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43279998789275305668612449893765959278609 : Int) * 11329240061465705900749556306428506250000 = (43279998789275305668612449893765959278609 : Int) * 11329240061465705900749556306428506250000 := rfl
  have hBridge26 : ((q11EdgeS004G000082P01U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P01AtanArgument_exact : q11EdgeS004G000082P01U / q11EdgeS004G000082Y = q11EdgeS004G000082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P01U = N3.frac (199758288170003278103) (106438902951250422500) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199758288170003278103 : Int) * 42575561180500169 * (58108735115000000000 : Int) = (199758288170003278103 : Int) * 106438902951250422500 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P01U / q11EdgeS004G000082Y) = N3.frac (199758288170003278103) (58108735115000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P01AtanArgument = N3.frac (199758288170003278103) (58108735115000000000) := rfl
  have hInt10 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199758288170003278103 : Int) * 58108735115000000000 = (199758288170003278103 : Int) * 58108735115000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P01U / q11EdgeS004G000082Y) = q11EdgeS004G000082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P01LogK : Int := 2
def q11EdgeS004G000082P01LogDown : Rat := ((1050089451295 : Rat) / 1099511627776)
def q11EdgeS004G000082P01LogUp : Rat := ((32815295353 : Rat) / 34359738368)
def q11EdgeS004G000082P01LogY : Rat := ((-49422176481 : Rat) / 2149601079071)
theorem q11EdgeS004G000082P01LogK_exact : logRed q11EdgeS004G000082P01LogArgument = q11EdgeS004G000082P01LogK := by
  have hBridge1 : q11EdgeS004G000082P01LogArgument = N3.frac (43279998789275305668612449893765959278609) (11329240061465705900749556306428506250000) := rfl
  have hInt2 : (11329240061465705900749556306428506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4376671364078542498179353332874696048289 : Int) * 43279998789275305668612449893765959278609 + (-16719773816309171642401385588087969255675 : Int) * 11329240061465705900749556306428506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P01LogArgument.num = (43279998789275305668612449893765959278609 : Int) ∧ q11EdgeS004G000082P01LogArgument.den = (11329240061465705900749556306428506250000 : Nat) := N3.canonical hInt2 (4376671364078542498179353332874696048289) (-16719773816309171642401385588087969255675) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 43279998789275305668612449893765959278609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (43279998789275305668612449893765959278609 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 43279998789275305668612449893765959278609 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (43279998789275305668612449893765959278609 : Int) * 1 * (22658480122931411801499112612857012500000 : Int) = (43279998789275305668612449893765959278609 : Int) * 11329240061465705900749556306428506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P01LogArgument / pow2z (1 : Int)) = N3.frac (43279998789275305668612449893765959278609) (22658480122931411801499112612857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (22658480122931411801499112612857012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22658480122931411801499112612857012499999 rfl
  have hInt41 : (4 : Int) * 22658480122931411801499112612857012500000 < (43279998789275305668612449893765959278609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39206075876100269799840899229869827835826 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 43279998789275305668612449893765959278609 : Int) - (Nat.log2 11329240061465705900749556306428506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082P01LogArgument (1) he hBridge42
theorem q11EdgeS004G000082P01LogDown_exact : rdn (q11EdgeS004G000082P01LogArgument / pow2z q11EdgeS004G000082P01LogK) = q11EdgeS004G000082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogArgument = N3.frac (43279998789275305668612449893765959278609) (11329240061465705900749556306428506250000) := rfl
  have hInt10 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43279998789275305668612449893765959278609 : Int) * 1 * (45316960245862823602998225225714025000000 : Int) = (43279998789275305668612449893765959278609 : Int) * 11329240061465705900749556306428506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P01LogArgument / pow2z q11EdgeS004G000082P01LogK) = N3.frac (43279998789275305668612449893765959278609) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45316960245862823602998225225714025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1050089451295 : Int) * 45316960245862823602998225225714025000000 ≤ (43279998789275305668612449893765959278609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3979815984253569864980124365599912043584 rfl
  have hInt18 : (43279998789275305668612449893765959278609 : Int) * 1099511627776 < ((1050089451295 : Int)+1) * 45316960245862823602998225225714025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41337144261609253738018100860114112956415 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P01LogArgument / pow2z q11EdgeS004G000082P01LogK)) = N3.frac (1050089451295) 1099511627776 := root129_rdn_cert (1050089451295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P01LogDown = N3.frac (1050089451295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1050089451295 : Int) * 1099511627776 = (1050089451295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P01LogArgument / pow2z q11EdgeS004G000082P01LogK)) = q11EdgeS004G000082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P01LogUp_exact : rup (q11EdgeS004G000082P01LogArgument / pow2z q11EdgeS004G000082P01LogK) = q11EdgeS004G000082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G000082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogArgument = N3.frac (43279998789275305668612449893765959278609) (11329240061465705900749556306428506250000) := rfl
  have hInt10 : (11329240061465705900749556306428506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43279998789275305668612449893765959278609 : Int) * 1 * (45316960245862823602998225225714025000000 : Int) = (43279998789275305668612449893765959278609 : Int) * 11329240061465705900749556306428506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P01LogArgument / pow2z q11EdgeS004G000082P01LogK) = N3.frac (43279998789275305668612449893765959278609) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45316960245862823602998225225714025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1050089451296 : Int)-1) * 45316960245862823602998225225714025000000 < (43279998789275305668612449893765959278609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3979815984253569864980124365599912043583 rfl
  have hInt18 : (43279998789275305668612449893765959278609 : Int) * 1099511627776 ≤ (1050089451296 : Int) * 45316960245862823602998225225714025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41337144261609253738018100860114112956416 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P01LogArgument / pow2z q11EdgeS004G000082P01LogK)) = N3.frac (1050089451296) 1099511627776 := root129_rup_cert (1050089451296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P01LogUp = N3.frac (32815295353) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1050089451296 : Int) * 34359738368 = (32815295353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P01LogArgument / pow2z q11EdgeS004G000082P01LogK)) = q11EdgeS004G000082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P01LogY_exact : logCoordinate q11EdgeS004G000082P01LogDown = q11EdgeS004G000082P01LogY := by
  have hBridge1 : q11EdgeS004G000082P01LogDown = N3.frac (1050089451295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1050089451295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-49422176481 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P01LogDown - (1 : Rat)) = N3.frac (-49422176481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1050089451295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2149601079071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P01LogDown + (1 : Rat)) = N3.frac (2149601079071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49422176481 : Int) * 1099511627776 * (2149601079071 : Int) = (-49422176481 : Int) * 1099511627776 * (2149601079071 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P01LogDown - (1 : Rat)) / (q11EdgeS004G000082P01LogDown + (1 : Rat))) = N3.frac (-49422176481) (2149601079071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P01LogDown = ((q11EdgeS004G000082P01LogDown - (1 : Rat)) / (q11EdgeS004G000082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P01LogDown = N3.frac (-49422176481) (2149601079071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt23 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49422176481 : Int) * 2149601079071 = (-49422176481 : Int) * 2149601079071 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P01LogDown = q11EdgeS004G000082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P01LogH0 : Rat := ((811177664920705757228439368641508249622771365845127166878862692971728245279240928740493640491837609406527569291537558030625292 : Rat) / 811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385)
def q11EdgeS004G000082P01LogH1 : Rat := ((175574512919344960026908953072803978625770643746600595556975288203401514550365317190797252410359481761 : Rat) / 526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955)
def q11EdgeS004G000082P01LogH2 : Rat := ((7599796577672489358718367189740401097160300232216198474058204644560197016672 : Rat) / 37984635048933103727194573250045189857188928371078675243687014854833458299585)
def q11EdgeS004G000082P01LogH3 : Rat := ((234964777842646236487401359064694233953202837745591 : Rat) / 1644077216319455867949606110484801525781727057151437)
def q11EdgeS004G000082P01LogH4 : Rat := ((50850615754328355522343700 : Rat) / 457457695115177551828081059)
def q11EdgeS004G000082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P01LogP1 : Rat := ((2442551528119109543361 : Rat) / 4620784799143207594223041)
def q11EdgeS004G000082P01LogP2 : Rat := ((5966057967516997178285772694535665939176321 : Rat) / 21351652159992933349994884551750669165996455287681)
def q11EdgeS004G000082P01LogP3 : Rat := ((14572404005405830263969807820610311980641863629911820794773954881 : Rat) / 98661389737488581109596294155961532096594619145658896736849389233333657921)
def q11EdgeS004G000082P01LogP4 : Rat := ((35593847671773043358123993256326585321477311294350744236176128784751198029091927095041 : Rat) / 455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761)
def q11EdgeS004G000082P01LogP5 : Rat := ((86939807022328056466241891145317599470375680921273636036201361245260263282109518035699818402429836757572801 : Rat) / 2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201)
def q11EdgeS004G000082P01LogP6 : Rat := ((212354958496767885153212367571437867597745958734530510207991840804090497040368450626572849802201515750984053042826197185823724161 : Rat) / 9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241)
theorem q11EdgeS004G000082P01LogH6_exact : hsum (q11EdgeS004G000082P01LogY ^ 2) 6 0 = q11EdgeS004G000082P01LogH6 := by
  have hBridge1 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt2 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge6 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge8 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P01LogH5_exact : hsum (q11EdgeS004G000082P01LogY ^ 2) 5 1 = q11EdgeS004G000082P01LogH5 := by
  have hBridge1 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt2 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge6 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge8 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2442551528119109543361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4620784799143207594223041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH6)) = q11EdgeS004G000082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 5 0 q11EdgeS004G000082P01LogH6 q11EdgeS004G000082P01LogH5 q11EdgeS004G000082P01LogH6_exact hBridge32
theorem q11EdgeS004G000082P01LogH4_exact : hsum (q11EdgeS004G000082P01LogY ^ 2) 4 2 = q11EdgeS004G000082P01LogH4 := by
  have hBridge1 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt2 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge6 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge8 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogH4 = N3.frac (50850615754328355522343700) (457457695115177551828081059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50828632790575283536453451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2442551528119109543361 : Int) * (1 : Int) * (50828632790575283536453451 : Int) = (2442551528119109543361 : Int) * 4620784799143207594223041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH5) = N3.frac (2442551528119109543361) (50828632790575283536453451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50828632790575283536453451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457457695115177551828081059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50828632790575283536453451 + (2442551528119109543361 : Int) * 9) * (457457695115177551828081059 : Int) = (50850615754328355522343700 : Int) * 9 * 50828632790575283536453451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH5)) = N3.frac (50850615754328355522343700) (457457695115177551828081059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457457695115177551828081059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457457695115177551828081059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50850615754328355522343700 : Int) * 457457695115177551828081059 = (50850615754328355522343700 : Int) * 457457695115177551828081059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH5)) = q11EdgeS004G000082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 4 1 q11EdgeS004G000082P01LogH5 q11EdgeS004G000082P01LogH4 q11EdgeS004G000082P01LogH5_exact hBridge32
theorem q11EdgeS004G000082P01LogH3_exact : hsum (q11EdgeS004G000082P01LogY ^ 2) 3 3 = q11EdgeS004G000082P01LogH3 := by
  have hBridge1 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt2 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge6 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge8 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogH3 = N3.frac (234964777842646236487401359064694233953202837745591) (1644077216319455867949606110484801525781727057151437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P01LogH4 = N3.frac (50850615754328355522343700) (457457695115177551828081059) := rfl
  have hInt19 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457457695115177551828081059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234868173759922266849943730069257360825961008164491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2442551528119109543361 : Int) * (50850615754328355522343700 : Int) * (234868173759922266849943730069257360825961008164491 : Int) = (13800583246281376779661285062410446748832797300 : Int) * 4620784799143207594223041 * 457457695115177551828081059 := rfl
  have hBridge23 : ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH4) = N3.frac (13800583246281376779661285062410446748832797300) (234868173759922266849943730069257360825961008164491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234868173759922266849943730069257360825961008164491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1644077216319455867949606110484801525781727057151437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234868173759922266849943730069257360825961008164491 + (13800583246281376779661285062410446748832797300 : Int) * 7) * (1644077216319455867949606110484801525781727057151437 : Int) = (234964777842646236487401359064694233953202837745591 : Int) * 7 * 234868173759922266849943730069257360825961008164491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH4)) = N3.frac (234964777842646236487401359064694233953202837745591) (1644077216319455867949606110484801525781727057151437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1644077216319455867949606110484801525781727057151437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1644077216319455867949606110484801525781727057151437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234964777842646236487401359064694233953202837745591 : Int) * 1644077216319455867949606110484801525781727057151437 = (234964777842646236487401359064694233953202837745591 : Int) * 1644077216319455867949606110484801525781727057151437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH4)) = q11EdgeS004G000082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 3 2 q11EdgeS004G000082P01LogH4 q11EdgeS004G000082P01LogH3 q11EdgeS004G000082P01LogH4_exact hBridge32
theorem q11EdgeS004G000082P01LogH2_exact : hsum (q11EdgeS004G000082P01LogY ^ 2) 2 4 = q11EdgeS004G000082P01LogH2 := by
  have hBridge1 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt2 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge6 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge8 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogH2 = N3.frac (7599796577672489358718367189740401097160300232216198474058204644560197016672) (37984635048933103727194573250045189857188928371078675243687014854833458299585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P01LogH3 = N3.frac (234964777842646236487401359064694233953202837745591) (1644077216319455867949606110484801525781727057151437) := rfl
  have hInt19 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1644077216319455867949606110484801525781727057151437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7596927009786620745438914650009037971437785674215735048737402970966691659917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2442551528119109543361 : Int) * (234964777842646236487401359064694233953202837745591 : Int) * (7596927009786620745438914650009037971437785674215735048737402970966691659917 : Int) = (573913577173722655890507946272625144502911600092685064160334718701071351 : Int) * 4620784799143207594223041 * 1644077216319455867949606110484801525781727057151437 := rfl
  have hBridge23 : ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH3) = N3.frac (573913577173722655890507946272625144502911600092685064160334718701071351) (7596927009786620745438914650009037971437785674215735048737402970966691659917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7596927009786620745438914650009037971437785674215735048737402970966691659917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37984635048933103727194573250045189857188928371078675243687014854833458299585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7596927009786620745438914650009037971437785674215735048737402970966691659917 + (573913577173722655890507946272625144502911600092685064160334718701071351 : Int) * 5) * (37984635048933103727194573250045189857188928371078675243687014854833458299585 : Int) = (7599796577672489358718367189740401097160300232216198474058204644560197016672 : Int) * 5 * 7596927009786620745438914650009037971437785674215735048737402970966691659917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH3)) = N3.frac (7599796577672489358718367189740401097160300232216198474058204644560197016672) (37984635048933103727194573250045189857188928371078675243687014854833458299585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37984635048933103727194573250045189857188928371078675243687014854833458299585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37984635048933103727194573250045189857188928371078675243687014854833458299585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7599796577672489358718367189740401097160300232216198474058204644560197016672 : Int) * 37984635048933103727194573250045189857188928371078675243687014854833458299585 = (7599796577672489358718367189740401097160300232216198474058204644560197016672 : Int) * 37984635048933103727194573250045189857188928371078675243687014854833458299585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH3)) = q11EdgeS004G000082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 2 3 q11EdgeS004G000082P01LogH3 q11EdgeS004G000082P01LogH2 q11EdgeS004G000082P01LogH3_exact hBridge32
theorem q11EdgeS004G000082P01LogH1_exact : hsum (q11EdgeS004G000082P01LogY ^ 2) 1 5 = q11EdgeS004G000082P01LogH1 := by
  have hBridge1 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt2 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge6 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge8 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogH1 = N3.frac (175574512919344960026908953072803978625770643746600595556975288203401514550365317190797252410359481761) (526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P01LogH2 = N3.frac (7599796577672489358718367189740401097160300232216198474058204644560197016672) (37984635048933103727194573250045189857188928371078675243687014854833458299585) := rfl
  have hInt19 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37984635048933103727194573250045189857188928371078675243687014854833458299585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175518824235112395073308840026773894948580517931164733025484370994071175678752910322434808421087737985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2442551528119109543361 : Int) * (7599796577672489358718367189740401097160300232216198474058204644560197016672 : Int) * (175518824235112395073308840026773894948580517931164733025484370994071175678752910322434808421087737985 : Int) = (18562894744188317866704348676694559063375271811954177163639069776779623870802289454147996423914592 : Int) * 4620784799143207594223041 * 37984635048933103727194573250045189857188928371078675243687014854833458299585 := rfl
  have hBridge23 : ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH2) = N3.frac (18562894744188317866704348676694559063375271811954177163639069776779623870802289454147996423914592) (175518824235112395073308840026773894948580517931164733025484370994071175678752910322434808421087737985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175518824235112395073308840026773894948580517931164733025484370994071175678752910322434808421087737985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175518824235112395073308840026773894948580517931164733025484370994071175678752910322434808421087737985 + (18562894744188317866704348676694559063375271811954177163639069776779623870802289454147996423914592 : Int) * 3) * (526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955 : Int) = (175574512919344960026908953072803978625770643746600595556975288203401514550365317190797252410359481761 : Int) * 3 * 175518824235112395073308840026773894948580517931164733025484370994071175678752910322434808421087737985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH2)) = N3.frac (175574512919344960026908953072803978625770643746600595556975288203401514550365317190797252410359481761) (526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175574512919344960026908953072803978625770643746600595556975288203401514550365317190797252410359481761 : Int) * 526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955 = (175574512919344960026908953072803978625770643746600595556975288203401514550365317190797252410359481761 : Int) * 526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH2)) = q11EdgeS004G000082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 1 4 q11EdgeS004G000082P01LogH2 q11EdgeS004G000082P01LogH1 q11EdgeS004G000082P01LogH2_exact hBridge32
theorem q11EdgeS004G000082P01LogH0_exact : hsum (q11EdgeS004G000082P01LogY ^ 2) 0 6 = q11EdgeS004G000082P01LogH0 := by
  have hBridge1 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt2 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge6 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge8 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P01LogH0 = N3.frac (811177664920705757228439368641508249622771365845127166878862692971728245279240928740493640491837609406527569291537558030625292) (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P01LogH1 = N3.frac (175574512919344960026908953072803978625770643746600595556975288203401514550365317190797252410359481761) (526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955) := rfl
  have hInt19 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2442551528119109543361 : Int) * (175574512919344960026908953072803978625770643746600595556975288203401514550365317190797252410359481761 : Int) * (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 : Int) = (142949931609971457644159519218966525636559895247594158388925536130766905399592520982538768859817673083583351755469772712907 : Int) * 4620784799143207594223041 * 526556472705337185219926520080321684845741553793494199076453112982213527036258730967304425263263213955 := rfl
  have hBridge23 : ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH1) = N3.frac (142949931609971457644159519218966525636559895247594158388925536130766905399592520982538768859817673083583351755469772712907) (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 + (142949931609971457644159519218966525636559895247594158388925536130766905399592520982538768859817673083583351755469772712907 : Int) * 1) * (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 : Int) = (811177664920705757228439368641508249622771365845127166878862692971728245279240928740493640491837609406527569291537558030625292 : Int) * 1 * 811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH1)) = N3.frac (811177664920705757228439368641508249622771365845127166878862692971728245279240928740493640491837609406527569291537558030625292) (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (811177664920705757228439368641508249622771365845127166878862692971728245279240928740493640491837609406527569291537558030625292 : Int) * 811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 = (811177664920705757228439368641508249622771365845127166878862692971728245279240928740493640491837609406527569291537558030625292 : Int) * 811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P01LogY ^ 2) * q11EdgeS004G000082P01LogH1)) = q11EdgeS004G000082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 0 5 q11EdgeS004G000082P01LogH1 q11EdgeS004G000082P01LogH0 q11EdgeS004G000082P01LogH1_exact hBridge32
theorem q11EdgeS004G000082P01LogP0_exact : (q11EdgeS004G000082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P01LogP0 := by
  have hBridge1 : q11EdgeS004G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P01LogP1_exact : (q11EdgeS004G000082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P01LogP1 := by
  have hBridge1 : q11EdgeS004G000082P01LogP1 = N3.frac (2442551528119109543361) (4620784799143207594223041) := rfl
  have hBridge2 : q11EdgeS004G000082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt4 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge8 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge10 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2442551528119109543361 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 1 * 4620784799143207594223041 := rfl
  have hBridge15 : (q11EdgeS004G000082P01LogP0 * (q11EdgeS004G000082P01LogY ^ 2)) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2442551528119109543361 : Int) * 4620784799143207594223041 = (2442551528119109543361 : Int) * 4620784799143207594223041 := rfl
  have hBridge19 : (q11EdgeS004G000082P01LogP0 * (q11EdgeS004G000082P01LogY ^ 2)) = q11EdgeS004G000082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 0 q11EdgeS004G000082P01LogP0 q11EdgeS004G000082P01LogP1 q11EdgeS004G000082P01LogP0_exact hBridge19
theorem q11EdgeS004G000082P01LogP2_exact : (q11EdgeS004G000082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P01LogP2 := by
  have hBridge1 : q11EdgeS004G000082P01LogP2 = N3.frac (5966057967516997178285772694535665939176321) (21351652159992933349994884551750669165996455287681) := rfl
  have hBridge2 : q11EdgeS004G000082P01LogP1 = N3.frac (2442551528119109543361) (4620784799143207594223041) := rfl
  have hBridge3 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt4 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge8 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge10 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge9.trans hBridge8
  have hInt11 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21351652159992933349994884551750669165996455287681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2442551528119109543361 : Int) * (2442551528119109543361 : Int) * (21351652159992933349994884551750669165996455287681 : Int) = (5966057967516997178285772694535665939176321 : Int) * 4620784799143207594223041 * 4620784799143207594223041 := rfl
  have hBridge15 : (q11EdgeS004G000082P01LogP1 * (q11EdgeS004G000082P01LogY ^ 2)) = N3.frac (5966057967516997178285772694535665939176321) (21351652159992933349994884551750669165996455287681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21351652159992933349994884551750669165996455287681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21351652159992933349994884551750669165996455287681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5966057967516997178285772694535665939176321 : Int) * 21351652159992933349994884551750669165996455287681 = (5966057967516997178285772694535665939176321 : Int) * 21351652159992933349994884551750669165996455287681 := rfl
  have hBridge19 : (q11EdgeS004G000082P01LogP1 * (q11EdgeS004G000082P01LogY ^ 2)) = q11EdgeS004G000082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 1 q11EdgeS004G000082P01LogP1 q11EdgeS004G000082P01LogP2 q11EdgeS004G000082P01LogP1_exact hBridge19
theorem q11EdgeS004G000082P01LogP3_exact : (q11EdgeS004G000082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P01LogP3 := by
  have hBridge1 : q11EdgeS004G000082P01LogP3 = N3.frac (14572404005405830263969807820610311980641863629911820794773954881) (98661389737488581109596294155961532096594619145658896736849389233333657921) := rfl
  have hBridge2 : q11EdgeS004G000082P01LogP2 = N3.frac (5966057967516997178285772694535665939176321) (21351652159992933349994884551750669165996455287681) := rfl
  have hBridge3 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt4 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge8 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge10 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge9.trans hBridge8
  have hInt11 : (21351652159992933349994884551750669165996455287681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98661389737488581109596294155961532096594619145658896736849389233333657921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5966057967516997178285772694535665939176321 : Int) * (2442551528119109543361 : Int) * (98661389737488581109596294155961532096594619145658896736849389233333657921 : Int) = (14572404005405830263969807820610311980641863629911820794773954881 : Int) * 21351652159992933349994884551750669165996455287681 * 4620784799143207594223041 := rfl
  have hBridge15 : (q11EdgeS004G000082P01LogP2 * (q11EdgeS004G000082P01LogY ^ 2)) = N3.frac (14572404005405830263969807820610311980641863629911820794773954881) (98661389737488581109596294155961532096594619145658896736849389233333657921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98661389737488581109596294155961532096594619145658896736849389233333657921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98661389737488581109596294155961532096594619145658896736849389233333657921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14572404005405830263969807820610311980641863629911820794773954881 : Int) * 98661389737488581109596294155961532096594619145658896736849389233333657921 = (14572404005405830263969807820610311980641863629911820794773954881 : Int) * 98661389737488581109596294155961532096594619145658896736849389233333657921 := rfl
  have hBridge19 : (q11EdgeS004G000082P01LogP2 * (q11EdgeS004G000082P01LogY ^ 2)) = q11EdgeS004G000082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 2 q11EdgeS004G000082P01LogP2 q11EdgeS004G000082P01LogP3 q11EdgeS004G000082P01LogP2_exact hBridge19
theorem q11EdgeS004G000082P01LogP4_exact : (q11EdgeS004G000082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P01LogP4 := by
  have hBridge1 : q11EdgeS004G000082P01LogP4 = N3.frac (35593847671773043358123993256326585321477311294350744236176128784751198029091927095041) (455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761) := rfl
  have hBridge2 : q11EdgeS004G000082P01LogP3 = N3.frac (14572404005405830263969807820610311980641863629911820794773954881) (98661389737488581109596294155961532096594619145658896736849389233333657921) := rfl
  have hBridge3 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt4 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge8 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge10 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge9.trans hBridge8
  have hInt11 : (98661389737488581109596294155961532096594619145658896736849389233333657921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14572404005405830263969807820610311980641863629911820794773954881 : Int) * (2442551528119109543361 : Int) * (455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761 : Int) = (35593847671773043358123993256326585321477311294350744236176128784751198029091927095041 : Int) * 98661389737488581109596294155961532096594619145658896736849389233333657921 * 4620784799143207594223041 := rfl
  have hBridge15 : (q11EdgeS004G000082P01LogP3 * (q11EdgeS004G000082P01LogY ^ 2)) = N3.frac (35593847671773043358123993256326585321477311294350744236176128784751198029091927095041) (455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35593847671773043358123993256326585321477311294350744236176128784751198029091927095041 : Int) * 455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761 = (35593847671773043358123993256326585321477311294350744236176128784751198029091927095041 : Int) * 455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761 := rfl
  have hBridge19 : (q11EdgeS004G000082P01LogP3 * (q11EdgeS004G000082P01LogY ^ 2)) = q11EdgeS004G000082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 3 q11EdgeS004G000082P01LogP3 q11EdgeS004G000082P01LogP4 q11EdgeS004G000082P01LogP3_exact hBridge19
theorem q11EdgeS004G000082P01LogP5_exact : (q11EdgeS004G000082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P01LogP5 := by
  have hBridge1 : q11EdgeS004G000082P01LogP5 = N3.frac (86939807022328056466241891145317599470375680921273636036201361245260263282109518035699818402429836757572801) (2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201) := rfl
  have hBridge2 : q11EdgeS004G000082P01LogP4 = N3.frac (35593847671773043358123993256326585321477311294350744236176128784751198029091927095041) (455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761) := rfl
  have hBridge3 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt4 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge8 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge10 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge9.trans hBridge8
  have hInt11 : (455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35593847671773043358123993256326585321477311294350744236176128784751198029091927095041 : Int) * (2442551528119109543361 : Int) * (2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201 : Int) = (86939807022328056466241891145317599470375680921273636036201361245260263282109518035699818402429836757572801 : Int) * 455893049961330896294308675394217908957351994626401903962297067517067988775981585253077424470357761 * 4620784799143207594223041 := rfl
  have hBridge15 : (q11EdgeS004G000082P01LogP4 * (q11EdgeS004G000082P01LogY ^ 2)) = N3.frac (86939807022328056466241891145317599470375680921273636036201361245260263282109518035699818402429836757572801) (2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86939807022328056466241891145317599470375680921273636036201361245260263282109518035699818402429836757572801 : Int) * 2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201 = (86939807022328056466241891145317599470375680921273636036201361245260263282109518035699818402429836757572801 : Int) * 2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201 := rfl
  have hBridge19 : (q11EdgeS004G000082P01LogP4 * (q11EdgeS004G000082P01LogY ^ 2)) = q11EdgeS004G000082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 4 q11EdgeS004G000082P01LogP4 q11EdgeS004G000082P01LogP5 q11EdgeS004G000082P01LogP4_exact hBridge19
theorem q11EdgeS004G000082P01LogP6_exact : (q11EdgeS004G000082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P01LogP6 := by
  have hBridge1 : q11EdgeS004G000082P01LogP6 = N3.frac (212354958496767885153212367571437867597745958734530510207991840804090497040368450626572849802201515750984053042826197185823724161) (9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241) := rfl
  have hBridge2 : q11EdgeS004G000082P01LogP5 = N3.frac (86939807022328056466241891145317599470375680921273636036201361245260263282109518035699818402429836757572801) (2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201) := rfl
  have hBridge3 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hInt4 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge8 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge10 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge9.trans hBridge8
  have hInt11 : (2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86939807022328056466241891145317599470375680921273636036201361245260263282109518035699818402429836757572801 : Int) * (2442551528119109543361 : Int) * (9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241 : Int) = (212354958496767885153212367571437867597745958734530510207991840804090497040368450626572849802201515750984053042826197185823724161 : Int) * 2106583675296352690313753789928024111940609885584102786286944850482071372399587886284444420059682575931023340103330099371201 * 4620784799143207594223041 := rfl
  have hBridge15 : (q11EdgeS004G000082P01LogP5 * (q11EdgeS004G000082P01LogY ^ 2)) = N3.frac (212354958496767885153212367571437867597745958734530510207991840804090497040368450626572849802201515750984053042826197185823724161) (9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212354958496767885153212367571437867597745958734530510207991840804090497040368450626572849802201515750984053042826197185823724161 : Int) * 9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241 = (212354958496767885153212367571437867597745958734530510207991840804090497040368450626572849802201515750984053042826197185823724161 : Int) * 9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241 := rfl
  have hBridge19 : (q11EdgeS004G000082P01LogP5 * (q11EdgeS004G000082P01LogY ^ 2)) = q11EdgeS004G000082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01LogY ^ 2) 5 q11EdgeS004G000082P01LogP5 q11EdgeS004G000082P01LogP6 q11EdgeS004G000082P01LogP5_exact hBridge19
def q11EdgeS004G000082P01LogPositive : QI := ⟨((1473679400537 : Rat) / 1099511627776), ((1473679400539 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P01LogPositive_exact : logPos q11EdgeS004G000082P01LogArgument q11EdgeS004G000082P01LogK = q11EdgeS004G000082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P01LogArgument q11EdgeS004G000082P01LogK q11EdgeS004G000082P01LogDown q11EdgeS004G000082P01LogUp q11EdgeS004G000082P01LogY q11EdgeS004G000082P01LogH0 q11EdgeS004G000082P01LogP6 q11EdgeS004G000082P01LogPositive
    q11EdgeS004G000082P01LogDown_exact q11EdgeS004G000082P01LogUp_exact q11EdgeS004G000082P01LogY_exact q11EdgeS004G000082P01LogH0_exact q11EdgeS004G000082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P01LogDown = N3.frac (1050089451295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P01LogUp = N3.frac (32815295353) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G000082P01LogY = N3.frac (-49422176481) (2149601079071) := rfl
  have hBridge7 : q11EdgeS004G000082P01LogH0 = N3.frac (811177664920705757228439368641508249622771365845127166878862692971728245279240928740493640491837609406527569291537558030625292) (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385) := rfl
  have hBridge8 : q11EdgeS004G000082P01LogP6 = N3.frac (212354958496767885153212367571437867597745958734530510207991840804090497040368450626572849802201515750984053042826197185823724161) (9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1050089451295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1050089451294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2149601079071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2149601079070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49422176481 : Int) * 1 < (0 : Int) * 2149601079071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49422176480 rfl
  have hBridge16 : q11EdgeS004G000082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082P01LogY) = N3.frac (49422176481) (2149601079071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49422176481) (2149601079071))
  have hInt18 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49422176481 : Int) * (811177664920705757228439368641508249622771365845127166878862692971728245279240928740493640491837609406527569291537558030625292 : Int) * (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 : Int) = (-40090165713156602804816671909208837934874008119111290555374689960615671681763100305931021751445765972082551202918325332829341984006157452 : Int) * 2149601079071 * 811034714989095785770795209122289283097134805949879572720473767435597478373841336219511101722977791733443985939782088257912385 := rfl
  have hBridge22 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0) = N3.frac (-40090165713156602804816671909208837934874008119111290555374689960615671681763100305931021751445765972082551202918325332829341984006157452) (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-40090165713156602804816671909208837934874008119111290555374689960615671681763100305931021751445765972082551202918325332829341984006157452 : Int) * (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 : Int) = (-80180331426313205609633343818417675869748016238222581110749379921231343363526200611862043502891531944165102405836650665658683968012314904 : Int) * 1 * 1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) = N3.frac (-80180331426313205609633343818417675869748016238222581110749379921231343363526200611862043502891531944165102405836650665658683968012314904) (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20924366999427613803202925595426073577681297117504407872385968020770487358693450639079312561732489341658898461377732112323299809170496128527722641825124647038111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49422176481 : Int) * (212354958496767885153212367571437867597745958734530510207991840804090497040368450626572849802201515750984053042826197185823724161 : Int) * (20924366999427613803202925595426073577681297117504407872385968020770487358693450639079312561732489341658898461377732112323299809170496128527722641825124647038111 : Int) = (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441 : Int) * 2149601079071 * 9734069824932617111713270488405086706324888275400489229486720631422296654821537506581696035129869286395477168461010636365878030892316456794246042241 := rfl
  have hBridge32 : ((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) = N3.frac (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441) (20924366999427613803202925595426073577681297117504407872385968020770487358693450639079312561732489341658898461377732112323299809170496128527722641825124647038111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2149601079071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49422176481 : Int) * (-49422176481 : Int) * (4620784799143207594223041 : Int) = (2442551528119109543361 : Int) * 2149601079071 * 2149601079071 := rfl
  have hBridge37 : (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) = N3.frac (2442551528119109543361) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082P01LogY ^ 2) = (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogY) := pow_two q11EdgeS004G000082P01LogY
  have hBridge39 : (q11EdgeS004G000082P01LogY ^ 2) = N3.frac (2442551528119109543361) (4620784799143207594223041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4620784799143207594223041 - (2442551528119109543361 : Int) * 1) * (4620784799143207594223041 : Int) = (4618342247615088484679680 : Int) * 1 * 4620784799143207594223041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2)) = N3.frac (4618342247615088484679680) (4620784799143207594223041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20924366999427613803202925595426073577681297117504407872385968020770487358693450639079312561732489341658898461377732112323299809170496128527722641825124647038111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4620784799143207594223041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20913306357824297055202116409165870495151457295264222770881667238360662162477484219100051615771516758295452116598360586582576340882798829567929354016456473313280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4618342247615088484679680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441 : Int) * 4620784799143207594223041 * (20913306357824297055202116409165870495151457295264222770881667238360662162477484219100051615771516758295452116598360586582576340882798829567929354016456473313280 : Int) = (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441 : Int) * 20924366999427613803202925595426073577681297117504407872385968020770487358693450639079312561732489341658898461377732112323299809170496128527722641825124647038111 * (4618342247615088484679680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))) = N3.frac (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441) (20913306357824297055202116409165870495151457295264222770881667238360662162477484219100051615771516758295452116598360586582576340882798829567929354016456473313280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20913306357824297055202116409165870495151457295264222770881667238360662162477484219100051615771516758295452116598360586582576340882798829567929354016456473313280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441 : Int) * (10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640 : Int) = (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441 : Int) * 1 * 20913306357824297055202116409165870495151457295264222770881667238360662162477484219100051615771516758295452116598360586582576340882798829567929354016456473313280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2)))) = N3.frac (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441) (10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G000082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G000082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((32815295353 : Int) * 1099511627776 - (1050089451295 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G000082P01LogUp - q11EdgeS004G000082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1050089451295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1050089451295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1050089451295 : Int) = (1 : Int) * 1099511627776 * (1050089451295 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082P01LogUp - q11EdgeS004G000082P01LogDown) / q11EdgeS004G000082P01LogDown) = N3.frac (1) (1050089451295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-80180331426313205609633343818417675869748016238222581110749379921231343363526200611862043502891531944165102405836650665658683968012314904 : Int) * 10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640 - (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441 : Int) * 1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335) * (805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280 : Int) = (-37030021205392204348717376100921175151855072833617850886213751552964377437959782159985445539950396868955461748854432719191667030622191649877811482307861208618029 : Int) * 1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 * 10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) = N3.frac (-37030021205392204348717376100921175151855072833617850886213751552964377437959782159985445539950396868955461748854432719191667030622191649877811482307861208618029) (805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37030021205392204348717376100921175151855072833617850886213751552964377437959782159985445539950396868955461748854432719191667030622191649877811482307861208618029 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280) * (76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 : Int) = (102916901381421484378415069975348881438894416751684860945516921842274853536882520537447742416752407460588859221378247755242046736177643296444091149615045995280758418669531088227 : Int) * 805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) + ((q11EdgeS004G000082P01LogK : Rat) * L2.lo)) = N3.frac (102916901381421484378415069975348881438894416751684860945516921842274853536882520537447742416752407460588859221378247755242046736177643296444091149615045995280758418669531088227) (76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (161032458955247087325056296350577202812666221173534515335788837735377098651076628487070397441440679038874981297807376516685837824797550987673056025926714844512256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-80180331426313205609633343818417675869748016238222581110749379921231343363526200611862043502891531944165102405836650665658683968012314904 : Int) * 10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640 + (10495044235442692888135201354187443667342112290382510304178344772827817491424097748131018411127509253770835118899221368327885646841605657441 : Int) * 1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335) * (161032458955247087325056296350577202812666221173534515335788837735377098651076628487070397441440679038874981297807376516685837824797550987673056025926714844512256 : Int) = (-7406004241078440869420227857732600089416450365014596912288613252049094170223263412993992329254217163148656982708159258822191684462342311831063418538850787474423 : Int) * 1743401098504601239091480029007030145743419979778213320662430825533909040010015922676805579987777108425579895775290928945806221349775194335 * 10456653178912148527601058204582935247575728647632111385440833619180331081238742109550025807885758379147726058299180293291288170441399414783964677008228236656640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) = N3.frac (-7406004241078440869420227857732600089416450365014596912288613252049094170223263412993992329254217163148656982708159258822191684462342311831063418538850787474423) (161032458955247087325056296350577202812666221173534515335788837735377098651076628487070397441440679038874981297807376516685837824797550987673056025926714844512256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (161032458955247087325056296350577202812666221173534515335788837735377098651076628487070397441440679038874981297807376516685837824797550987673056025926714844512256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1050089451295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7406004241078440869420227857732600089416450365014596912288613252049094170223263412993992329254217163148656982708159258822191684462342311831063418538850787474423 : Int) * 1050089451295 + (1 : Int) * 161032458955247087325056296350577202812666221173534515335788837735377098651076628487070397441440679038874981297807376516685837824797550987673056025926714844512256) * (805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280 : Int) = (-37030021204625448435227835037535296539055645660075444473600208527580464622479601947823667998876664593978388682073244375806706200389643337505333457584276903832531 : Int) * 161032458955247087325056296350577202812666221173534515335788837735377098651076628487070397441440679038874981297807376516685837824797550987673056025926714844512256 * 1050089451295 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) + ((q11EdgeS004G000082P01LogUp - q11EdgeS004G000082P01LogDown) / q11EdgeS004G000082P01LogDown)) = N3.frac (-37030021204625448435227835037535296539055645660075444473600208527580464622479601947823667998876664593978388682073244375806706200389643337505333457584276903832531) (805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37030021204625448435227835037535296539055645660075444473600208527580464622479601947823667998876664593978388682073244375806706200389643337505333457584276903832531 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280) * (76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 : Int) = (102916901381494607920733401279225600864672804788131258578186390267750856990026409830118521504542371999148560858760334998682074988131781296697705232234861804021586795464276261533 : Int) * 805162294776235436625281481752886014063331105867672576678944188676885493255383142435351987207203395194374906489036882583429189123987754938365280129633574222561280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) + ((q11EdgeS004G000082P01LogUp - q11EdgeS004G000082P01LogDown) / q11EdgeS004G000082P01LogDown)) + ((q11EdgeS004G000082P01LogK : Rat) * L2.hi)) = N3.frac (102916901381494607920733401279225600864672804788131258578186390267750856990026409830118521504542371999148560858760334998682074988131781296697705232234861804021586795464276261533) (76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1473679400537 : Int) * 76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 ≤ (102916901381421484378415069975348881438894416751684860945516921842274853536882520537447742416752407460588859221378247755242046736177643296444091149615045995280758418669531088227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56413011673480182522662814295372714890679740541332750005889901215267448240968022846716332329088810361801437223692205197349971735049546207225595610850173507151835031105439793152 rfl
  have hInt115 : (102916901381421484378415069975348881438894416751684860945516921842274853536882520537447742416752407460588859221378247755242046736177643296444091149615045995280758418669531088227 : Int) * 1099511627776 < ((1473679400537 : Int)+1) * 76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20373248433201206010479416859344350354312621086977699277609262286175031203095463484780095894254408936978518305428896428419566107127630739258520002098585020848164968894560206847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) + ((q11EdgeS004G000082P01LogK : Rat) * L2.lo))) = N3.frac (1473679400537) 1099511627776 := root129_rdn_cert (1473679400537 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1473679400539 : Int)-1) * 76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 < (102916901381494607920733401279225600864672804788131258578186390267750856990026409830118521504542371999148560858760334998682074988131781296697705232234861804021586795464276261533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60026936609974466679068858209091095440230454580782445394147042107059629728890117801264220294839856937892717993761344713102559450661090068972110419827512459393965975904723140607 rfl
  have hInt119 : (102916901381494607920733401279225600864672804788131258578186390267750856990026409830118521504542371999148560858760334998682074988131781296697705232234861804021586795464276261533 : Int) * 1099511627776 ≤ (1473679400539 : Int) * 76786260106681388533142231154717065244992361628310449283499163501442479444063486331496428223343219298779955529121101625769537842177176946484115612948758528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16759323496706921854073372945625969804761907047528003889352121394382849715173368530232207928503362360887237535359756912666978391516086877512005193121246068606034024095276859392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) + ((q11EdgeS004G000082P01LogUp - q11EdgeS004G000082P01LogDown) / q11EdgeS004G000082P01LogDown)) + ((q11EdgeS004G000082P01LogK : Rat) * L2.hi))) = N3.frac (1473679400539) 1099511627776 := root129_rup_cert (1473679400539 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082P01LogPositive.lo = N3.frac (1473679400537) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G000082P01LogPositive.hi = N3.frac (1473679400539) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1473679400537 : Int) * 1099511627776 = (1473679400537 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) + ((q11EdgeS004G000082P01LogK : Rat) * L2.lo))) = q11EdgeS004G000082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1473679400539 : Int) * 1099511627776 = (1473679400539 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082P01LogY * q11EdgeS004G000082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P01LogY) * q11EdgeS004G000082P01LogP6) / ((1 : Rat) - (q11EdgeS004G000082P01LogY ^ 2))))) + ((q11EdgeS004G000082P01LogUp - q11EdgeS004G000082P01LogDown) / q11EdgeS004G000082P01LogDown)) + ((q11EdgeS004G000082P01LogK : Rat) * L2.hi))) = q11EdgeS004G000082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082P01LogValue : QI := ⟨((1473679400537 : Rat) / 1099511627776), ((1473679400539 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P01LogValue_exact : logI q11EdgeS004G000082P01LogArgument = q11EdgeS004G000082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P01LogArgument q11EdgeS004G000082P01LogK q11EdgeS004G000082P01LogPositive q11EdgeS004G000082P01LogValue q11EdgeS004G000082P01LogK_exact q11EdgeS004G000082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P01LogArgument = N3.frac (43279998789275305668612449893765959278609) (11329240061465705900749556306428506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11329240061465705900749556306428506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11329240061465705900749556306428506249999 rfl
  have hInt7 : (0 : Int) * 11329240061465705900749556306428506250000 < (43279998789275305668612449893765959278609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43279998789275305668612449893765959278608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P01LogPositive.lo = N3.frac (1473679400537) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082P01LogPositive.hi = N3.frac (1473679400539) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G000082P01LogValue.lo = N3.frac (1473679400537) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082P01LogValue.hi = N3.frac (1473679400539) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1473679400537 : Int) * 1099511627776 = (1473679400537 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082P01LogPositive.lo = q11EdgeS004G000082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1473679400539 : Int) * 1099511627776 = (1473679400539 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G000082P01LogPositive.hi = q11EdgeS004G000082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P01AtanMagnitude : Rat := ((199758288170003278103 : Rat) / 58108735115000000000)
def q11EdgeS004G000082P01AtanReduced : Rat := ((58108735115000000000 : Rat) / 199758288170003278103)
def q11EdgeS004G000082P01AtanRatio : Rat := ((32676652289996721897 : Rat) / 857141887795013112412)
def q11EdgeS004G000082P01AtanDown : Rat := ((41916466411 : Rat) / 1099511627776)
def q11EdgeS004G000082P01AtanUp : Rat := ((10479116603 : Rat) / 274877906944)
def q11EdgeS004G000082P01AtanIndex : Nat := 1
theorem q11EdgeS004G000082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P01AtanArgument = q11EdgeS004G000082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P01AtanArgument = N3.frac (199758288170003278103) (58108735115000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58108735115000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108735114999999999 rfl
  have hInt5 : (0 : Int) * 58108735115000000000 ≤ (199758288170003278103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199758288170003278103 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P01AtanMagnitude = N3.frac (199758288170003278103) (58108735115000000000) := rfl
  have hInt8 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199758288170003278103 : Int) * 58108735115000000000 = (199758288170003278103 : Int) * 58108735115000000000 := rfl
  have hBridge11 : q11EdgeS004G000082P01AtanArgument = q11EdgeS004G000082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P01AtanMagnitude = q11EdgeS004G000082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P01AtanMagnitude = N3.frac (199758288170003278103) (58108735115000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58108735115000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108735114999999999 rfl
  have hInt5 : (1 : Int) * 58108735115000000000 < (199758288170003278103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141649553055003278102 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (58108735115000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 58108735115000000000 * (199758288170003278103 : Int) = (58108735115000000000 : Int) * 1 * (199758288170003278103 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P01AtanMagnitude) = N3.frac (58108735115000000000) (199758288170003278103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P01AtanReduced = N3.frac (58108735115000000000) (199758288170003278103) := rfl
  have hInt14 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (58108735115000000000 : Int) * 199758288170003278103 = (58108735115000000000 : Int) * 199758288170003278103 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P01AtanMagnitude) = q11EdgeS004G000082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P01AtanIndex_exact : atIdx q11EdgeS004G000082P01AtanReduced = q11EdgeS004G000082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P01AtanReduced = N3.frac (58108735115000000000) (199758288170003278103) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (199758288170003278103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199758288170003278102 rfl
  have hInt12 : (1 : Int) * 199758288170003278103 ≤ (58108735115000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265111592749996721897 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (199758288170003278103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199758288170003278102 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (58108735115000000000 : Int) * 8 < (3 : Int) * 199758288170003278103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134404983590009834308 rfl
  have hBridge25 : q11EdgeS004G000082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G000082P01AtanIndex]
theorem q11EdgeS004G000082P01AtanRatio_exact : (q11EdgeS004G000082P01AtanReduced - (q11EdgeS004G000082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P01AtanReduced * ((q11EdgeS004G000082P01AtanIndex : Rat) / 4)) = q11EdgeS004G000082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P01AtanReduced = N3.frac (58108735115000000000) (199758288170003278103) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G000082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G000082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799033152680013112412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((58108735115000000000 : Int) * 4 - (1 : Int) * 199758288170003278103) * (799033152680013112412 : Int) = (32676652289996721897 : Int) * 199758288170003278103 * 4 := rfl
  have hBridge16 : (q11EdgeS004G000082P01AtanReduced - ((q11EdgeS004G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (32676652289996721897) (799033152680013112412) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58108735115000000000 : Int) * (1 : Int) * (199758288170003278103 : Int) = (14527183778750000000 : Int) * 199758288170003278103 * 4 := rfl
  have hBridge22 : (q11EdgeS004G000082P01AtanReduced * ((q11EdgeS004G000082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14527183778750000000) (199758288170003278103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 199758288170003278103 + (14527183778750000000 : Int) * 1) * (199758288170003278103 : Int) = (214285471948753278103 : Int) * 1 * 199758288170003278103 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P01AtanReduced * ((q11EdgeS004G000082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (214285471948753278103) (199758288170003278103) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799033152680013112412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199758288170003278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (857141887795013112412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214285471948753278103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32676652289996721897 : Int) * 199758288170003278103 * (857141887795013112412 : Int) = (32676652289996721897 : Int) * 799033152680013112412 * (214285471948753278103 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P01AtanReduced - ((q11EdgeS004G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P01AtanReduced * ((q11EdgeS004G000082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32676652289996721897) (857141887795013112412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P01AtanRatio = N3.frac (32676652289996721897) (857141887795013112412) := rfl
  have hInt35 : (857141887795013112412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (857141887795013112412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32676652289996721897 : Int) * 857141887795013112412 = (32676652289996721897 : Int) * 857141887795013112412 := rfl
  have hBridge38 : ((q11EdgeS004G000082P01AtanReduced - ((q11EdgeS004G000082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P01AtanReduced * ((q11EdgeS004G000082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P01AtanDown_exact : rdn q11EdgeS004G000082P01AtanRatio = q11EdgeS004G000082P01AtanDown := by
  have hBridge1 : q11EdgeS004G000082P01AtanRatio = N3.frac (32676652289996721897) (857141887795013112412) := rfl
  have hInt2 : 0 < (857141887795013112412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41916466411 : Int) * 857141887795013112412 ≤ (32676652289996721897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423855714952287417740 rfl
  have hInt4 : (32676652289996721897 : Int) * 1099511627776 < ((41916466411 : Int)+1) * 857141887795013112412 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433286172842725694671 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P01AtanRatio) = N3.frac (41916466411) 1099511627776 := root129_rdn_cert (41916466411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41916466411 : Int) * 1099511627776 = (41916466411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P01AtanRatio) = q11EdgeS004G000082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P01AtanUp_exact : rup q11EdgeS004G000082P01AtanRatio = q11EdgeS004G000082P01AtanUp := by
  have hBridge1 : q11EdgeS004G000082P01AtanRatio = N3.frac (32676652289996721897) (857141887795013112412) := rfl
  have hInt2 : 0 < (857141887795013112412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41916466412 : Int)-1) * 857141887795013112412 < (32676652289996721897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423855714952287417739 rfl
  have hInt4 : (32676652289996721897 : Int) * 1099511627776 ≤ (41916466412 : Int) * 857141887795013112412 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 433286172842725694672 rfl
  have hBridge5 : (rup q11EdgeS004G000082P01AtanRatio) = N3.frac (41916466412) 1099511627776 := root129_rup_cert (41916466412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P01AtanUp = N3.frac (10479116603) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41916466412 : Int) * 274877906944 = (10479116603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P01AtanRatio) = q11EdgeS004G000082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P01AtanH0 : Rat := ((8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G000082P01AtanH1 : Rat := ((2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G000082P01AtanH2 : Rat := ((1223155368216691647579960646050308693266474690945745291320184298870548143693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G000082P01AtanH3 : Rat := ((144525303128772825064675495036299001620105399990415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082P01AtanH4 : Rat := ((13282371104353460500779647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P01AtanP1 : Rat := ((1756990156384491220921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082P01AtanP2 : Rat := ((3087014409631998916601070006317321228088241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082P01AtanP3 : Rat := ((5423853930340503618430872265920085872264810158293394900813289961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082P01AtanP4 : Rat := ((9529657965275598805439207459223509556006556469774556709736057534594321468967682474081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082P01AtanP5 : Rat := ((16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082P01AtanP6 : Rat := ((29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082P01AtanH6_exact : hsum (-q11EdgeS004G000082P01AtanDown ^ 2) 6 0 = q11EdgeS004G000082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge8 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (-1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P01AtanH5_exact : hsum (-q11EdgeS004G000082P01AtanDown ^ 2) 5 1 = q11EdgeS004G000082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge8 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (-1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1756990156384491220921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH6)) = q11EdgeS004G000082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P01AtanDown ^ 2) 5 0 q11EdgeS004G000082P01AtanH6 q11EdgeS004G000082P01AtanH5 q11EdgeS004G000082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b78e4b842db346b6 : q11EdgeS004G000082P01AtanH4 = N3.frac (13282371104353460500779647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanH4_exact : hsum (-q11EdgeS004G000082P01AtanDown ^ 2) 4 2 = q11EdgeS004G000082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge8 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (-1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P01AtanH4 = N3.frac (13282371104353460500779647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b78e4b842db346b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1756990156384491220921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1756990156384491220921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH5) = N3.frac (-1756990156384491220921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1756990156384491220921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282371104353460500779647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH5)) = N3.frac (13282371104353460500779647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282371104353460500779647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282371104353460500779647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH5)) = q11EdgeS004G000082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P01AtanDown ^ 2) 4 1 q11EdgeS004G000082P01AtanH5 q11EdgeS004G000082P01AtanH4 q11EdgeS004G000082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_040cb4211dc976cd : q11EdgeS004G000082P01AtanH3 = N3.frac (144525303128772825064675495036299001620105399990415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanH3_exact : hsum (-q11EdgeS004G000082P01AtanDown ^ 2) 3 3 = q11EdgeS004G000082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge8 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (-1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P01AtanH3 = N3.frac (144525303128772825064675495036299001620105399990415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_040cb4211dc976cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P01AtanH4 = N3.frac (13282371104353460500779647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b78e4b842db346b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1756990156384491220921 : Int) * (13282371104353460500779647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23336995283794833927043343230431046547417394887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH4) = N3.frac (-23336995283794833927043343230431046547417394887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23336995283794833927043343230431046547417394887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144525303128772825064675495036299001620105399990415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH4)) = N3.frac (144525303128772825064675495036299001620105399990415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144525303128772825064675495036299001620105399990415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144525303128772825064675495036299001620105399990415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH4)) = q11EdgeS004G000082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P01AtanDown ^ 2) 3 2 q11EdgeS004G000082P01AtanH4 q11EdgeS004G000082P01AtanH3 q11EdgeS004G000082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e2f66d5a2e388645 : q11EdgeS004G000082P01AtanH2 = N3.frac (1223155368216691647579960646050308693266474690945745291320184298870548143693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanH2_exact : hsum (-q11EdgeS004G000082P01AtanDown ^ 2) 2 4 = q11EdgeS004G000082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge8 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (-1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P01AtanH2 = N3.frac (1223155368216691647579960646050308693266474690945745291320184298870548143693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2f66d5a2e388645
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P01AtanH3 = N3.frac (144525303128772825064675495036299001620105399990415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_040cb4211dc976cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1756990156384491220921 : Int) * (144525303128772825064675495036299001620105399990415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-253929534945738564252904392906767640394329917811729331617759725047472215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH3) = N3.frac (-253929534945738564252904392906767640394329917811729331617759725047472215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-253929534945738564252904392906767640394329917811729331617759725047472215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223155368216691647579960646050308693266474690945745291320184298870548143693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH3)) = N3.frac (1223155368216691647579960646050308693266474690945745291320184298870548143693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223155368216691647579960646050308693266474690945745291320184298870548143693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223155368216691647579960646050308693266474690945745291320184298870548143693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH3)) = q11EdgeS004G000082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P01AtanDown ^ 2) 2 3 q11EdgeS004G000082P01AtanH3 q11EdgeS004G000082P01AtanH2 q11EdgeS004G000082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1fe1171a72cfb0ce : q11EdgeS004G000082P01AtanH1 = N3.frac (2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanH1_exact : hsum (-q11EdgeS004G000082P01AtanDown ^ 2) 1 5 = q11EdgeS004G000082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge8 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (-1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P01AtanH1 = N3.frac (2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1fe1171a72cfb0ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P01AtanH2 = N3.frac (1223155368216691647579960646050308693266474690945745291320184298870548143693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2f66d5a2e388645
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1756990156384491220921 : Int) * (1223155368216691647579960646050308693266474690945745291320184298870548143693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2149071941685575000587123168047194778603434642677783752452191808451299491796145903205031715801253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH2) = N3.frac (-2149071941685575000587123168047194778603434642677783752452191808451299491796145903205031715801253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2149071941685575000587123168047194778603434642677783752452191808451299491796145903205031715801253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH2)) = N3.frac (2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH2)) = q11EdgeS004G000082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P01AtanDown ^ 2) 1 4 q11EdgeS004G000082P01AtanH2 q11EdgeS004G000082P01AtanH1 q11EdgeS004G000082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f705bd35f125877a : q11EdgeS004G000082P01AtanH0 = N3.frac (8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanH0_exact : hsum (-q11EdgeS004G000082P01AtanDown ^ 2) 0 6 = q11EdgeS004G000082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge8 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (-1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P01AtanH0 = N3.frac (8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f705bd35f125877a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P01AtanH1 = N3.frac (2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1fe1171a72cfb0ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1756990156384491220921 : Int) * (2464915954546965570165662947457785497587520288679256165536380865226212483784843689373316178695944027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4330833068454100491283412021406020983720250314734084500096873217722418008888768774970644800246598983471363940571907388867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH1) = N3.frac (-4330833068454100491283412021406020983720250314734084500096873217722418008888768774970644800246598983471363940571907388867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4330833068454100491283412021406020983720250314734084500096873217722418008888768774970644800246598983471363940571907388867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH1)) = N3.frac (8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P01AtanDown ^ 2)) * q11EdgeS004G000082P01AtanH1)) = q11EdgeS004G000082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P01AtanDown ^ 2) 0 5 q11EdgeS004G000082P01AtanH1 q11EdgeS004G000082P01AtanH0 q11EdgeS004G000082P01AtanH1_exact hBridge33
theorem q11EdgeS004G000082P01AtanP0_exact : (q11EdgeS004G000082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ee5f026b67e3451 : q11EdgeS004G000082P01AtanP1 = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanP1_exact : (q11EdgeS004G000082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P01AtanP1 = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ee5f026b67e3451
  have hBridge2 : q11EdgeS004G000082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge10 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1756990156384491220921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P01AtanP0 * (q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1756990156384491220921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1756990156384491220921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P01AtanP0 * (q11EdgeS004G000082P01AtanDown ^ 2)) = q11EdgeS004G000082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01AtanDown ^ 2) 0 q11EdgeS004G000082P01AtanP0 q11EdgeS004G000082P01AtanP1 q11EdgeS004G000082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_67c2e32d08be7269 : q11EdgeS004G000082P01AtanP2 = N3.frac (3087014409631998916601070006317321228088241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanP2_exact : (q11EdgeS004G000082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P01AtanP2 = N3.frac (3087014409631998916601070006317321228088241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67c2e32d08be7269
  have hBridge2 : q11EdgeS004G000082P01AtanP1 = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ee5f026b67e3451
  have hBridge3 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge10 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1756990156384491220921 : Int) * (1756990156384491220921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3087014409631998916601070006317321228088241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P01AtanP1 * (q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (3087014409631998916601070006317321228088241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3087014409631998916601070006317321228088241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3087014409631998916601070006317321228088241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P01AtanP1 * (q11EdgeS004G000082P01AtanDown ^ 2)) = q11EdgeS004G000082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01AtanDown ^ 2) 1 q11EdgeS004G000082P01AtanP1 q11EdgeS004G000082P01AtanP2 q11EdgeS004G000082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c51324d64c27bd2 : q11EdgeS004G000082P01AtanP3 = N3.frac (5423853930340503618430872265920085872264810158293394900813289961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanP3_exact : (q11EdgeS004G000082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P01AtanP3 = N3.frac (5423853930340503618430872265920085872264810158293394900813289961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c51324d64c27bd2
  have hBridge2 : q11EdgeS004G000082P01AtanP2 = N3.frac (3087014409631998916601070006317321228088241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67c2e32d08be7269
  have hBridge3 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge10 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3087014409631998916601070006317321228088241 : Int) * (1756990156384491220921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5423853930340503618430872265920085872264810158293394900813289961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P01AtanP2 * (q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (5423853930340503618430872265920085872264810158293394900813289961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5423853930340503618430872265920085872264810158293394900813289961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5423853930340503618430872265920085872264810158293394900813289961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P01AtanP2 * (q11EdgeS004G000082P01AtanDown ^ 2)) = q11EdgeS004G000082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01AtanDown ^ 2) 2 q11EdgeS004G000082P01AtanP2 q11EdgeS004G000082P01AtanP3 q11EdgeS004G000082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be93614177c9d9d4 : q11EdgeS004G000082P01AtanP4 = N3.frac (9529657965275598805439207459223509556006556469774556709736057534594321468967682474081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanP4_exact : (q11EdgeS004G000082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P01AtanP4 = N3.frac (9529657965275598805439207459223509556006556469774556709736057534594321468967682474081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be93614177c9d9d4
  have hBridge2 : q11EdgeS004G000082P01AtanP3 = N3.frac (5423853930340503618430872265920085872264810158293394900813289961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c51324d64c27bd2
  have hBridge3 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge10 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5423853930340503618430872265920085872264810158293394900813289961 : Int) * (1756990156384491220921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9529657965275598805439207459223509556006556469774556709736057534594321468967682474081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P01AtanP3 * (q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (9529657965275598805439207459223509556006556469774556709736057534594321468967682474081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9529657965275598805439207459223509556006556469774556709736057534594321468967682474081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9529657965275598805439207459223509556006556469774556709736057534594321468967682474081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P01AtanP3 * (q11EdgeS004G000082P01AtanDown ^ 2)) = q11EdgeS004G000082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01AtanDown ^ 2) 3 q11EdgeS004G000082P01AtanP3 q11EdgeS004G000082P01AtanP4 q11EdgeS004G000082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cecd26658e8ea68c : q11EdgeS004G000082P01AtanP5 = N3.frac (16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanP5_exact : (q11EdgeS004G000082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P01AtanP5 = N3.frac (16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cecd26658e8ea68c
  have hBridge2 : q11EdgeS004G000082P01AtanP4 = N3.frac (9529657965275598805439207459223509556006556469774556709736057534594321468967682474081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be93614177c9d9d4
  have hBridge3 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge10 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9529657965275598805439207459223509556006556469774556709736057534594321468967682474081 : Int) * (1756990156384491220921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P01AtanP4 * (q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P01AtanP4 * (q11EdgeS004G000082P01AtanDown ^ 2)) = q11EdgeS004G000082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01AtanDown ^ 2) 4 q11EdgeS004G000082P01AtanP4 q11EdgeS004G000082P01AtanP5 q11EdgeS004G000082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9bed9ca011ddb47 : q11EdgeS004G000082P01AtanP6 = N3.frac (29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanP6_exact : (q11EdgeS004G000082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P01AtanP6 = N3.frac (29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9bed9ca011ddb47
  have hBridge2 : q11EdgeS004G000082P01AtanP5 = N3.frac (16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cecd26658e8ea68c
  have hBridge3 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41916466411 : Int) * (41916466411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756990156384491220921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P01AtanDown ^ 2) = (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanDown) := pow_two q11EdgeS004G000082P01AtanDown
  have hBridge10 : (q11EdgeS004G000082P01AtanDown ^ 2) = N3.frac (1756990156384491220921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16743515238700286754190394369250167705314907900667479204414553389479821643608949445130988594587257627448601 : Int) * (1756990156384491220921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P01AtanP5 * (q11EdgeS004G000082P01AtanDown ^ 2)) = N3.frac (29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P01AtanP5 * (q11EdgeS004G000082P01AtanDown ^ 2)) = q11EdgeS004G000082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P01AtanDown ^ 2) 5 q11EdgeS004G000082P01AtanP5 q11EdgeS004G000082P01AtanP6 q11EdgeS004G000082P01AtanP5_exact hBridge19
def q11EdgeS004G000082P01AtanSeries : QI := ⟨((5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149 : Rat) / (45045 * 2 ^ 520)), ((5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G000082P01AtanShifted : QI := ⟨((4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082P01AtanPositive : QI := ⟨((18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082P01AtanValue : QI := ⟨((1415855759819 : Rat) / 1099511627776), ((1415855759821 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_09080abd2b082b3a : q11EdgeS004G000082P01AtanSeries.lo = N3.frac (5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aadf24ea5419872b : q11EdgeS004G000082P01AtanSeries.hi = N3.frac (5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanSeries_exact : atser q11EdgeS004G000082P01AtanRatio = q11EdgeS004G000082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P01AtanRatio q11EdgeS004G000082P01AtanDown q11EdgeS004G000082P01AtanUp q11EdgeS004G000082P01AtanH0 q11EdgeS004G000082P01AtanP6 q11EdgeS004G000082P01AtanSeries
    q11EdgeS004G000082P01AtanDown_exact q11EdgeS004G000082P01AtanUp_exact q11EdgeS004G000082P01AtanH0_exact q11EdgeS004G000082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P01AtanDown = N3.frac (41916466411) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P01AtanUp = N3.frac (10479116603) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G000082P01AtanH0 = N3.frac (8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f705bd35f125877a
  have hBridge7 : q11EdgeS004G000082P01AtanP6 = N3.frac (29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9bed9ca011ddb47
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41916466411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41916466411 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (41916466411 : Int) * (8943164994502684162666476518969030123568710321838525387458137797195621592279465970616750504315430986941933126944998157158973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (374865875100102760353751023203085555523815025655933549169159793644759802469048572282374535468105073513140119522998214299010990941755903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanH0) = N3.frac (374865875100102760353751023203085555523815025655933549169159793644759802469048572282374535468105073513140119522998214299010990941755903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41916466411 : Int) * (29418191457670128678126956659841842703510882741819920671001390118597209954198699949441335000078665837967687930218638360663381521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1233106634107797077054756409225913352254059348220454289816714350640487257483484654850625116745796078954865759630339666730902735202674591131 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanP6) = N3.frac (1233106634107797077054756409225913352254059348220454289816714350640487257483484654850625116745796078954865759630339666730902735202674591131) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1233106634107797077054756409225913352254059348220454289816714350640487257483484654850625116745796078954865759630339666730902735202674591131 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1233106634107797077054756409225913352254059348220454289816714350640487257483484654850625116745796078954865759630339666730902735202674591131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanP6) / (13 : Rat)) = N3.frac (1233106634107797077054756409225913352254059348220454289816714350640487257483484654850625116745796078954865759630339666730902735202674591131) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((374865875100102760353751023203085555523815025655933549169159793644759802469048572282374535468105073513140119522998214299010990941755903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1233106634107797077054756409225913352254059348220454289816714350640487257483484654850625116745796078954865759630339666730902735202674591131 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanH0) - ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanP6) / (13 : Rat))) = N3.frac (5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((374865875100102760353751023203085555523815025655933549169159793644759802469048572282374535468105073513140119522998214299010990941755903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1233106634107797077054756409225913352254059348220454289816714350640487257483484654850625116745796078954865759630339666730902735202674591131 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5891405458912310224053063842644402962148796952067805234834709177614420027950767993472415673012393496886633851138561042443871453135092535226779096504661459508979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanH0) + ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanP6) / (13 : Rat))) = N3.frac (5891405458912310224053063842644402962148796952067805234834709177614420027950767993472415673012393496886633851138561042443871453135092535226779096504661459508979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10479116603 : Int) * 1099511627776 - (41916466411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G000082P01AtanUp - q11EdgeS004G000082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5891405458912310224053063842644402962148796952067805234834709177614420027950767993472415673012393496886633851138561042443871453135092535226779096504661459508979 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanH0) + ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P01AtanUp - q11EdgeS004G000082P01AtanDown)) = N3.frac (5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082P01AtanSeries.lo = N3.frac (5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09080abd2b082b3a
  have hBridge52 : q11EdgeS004G000082P01AtanSeries.hi = N3.frac (5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aadf24ea5419872b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanH0) - ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanP6) / (13 : Rat))) = q11EdgeS004G000082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanH0) + ((q11EdgeS004G000082P01AtanDown * q11EdgeS004G000082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P01AtanUp - q11EdgeS004G000082P01AtanDown)) = q11EdgeS004G000082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aebdb45b69e01378 : q11EdgeS004G000082P01AtanShifted.lo = N3.frac (4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_712f4facf68be5f2 : q11EdgeS004G000082P01AtanShifted.hi = N3.frac (4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanShifted_exact : atanS q11EdgeS004G000082P01AtanReduced = q11EdgeS004G000082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P01AtanReduced q11EdgeS004G000082P01AtanRatio q11EdgeS004G000082P01AtanIndex q11EdgeS004G000082P01AtanSeries q11EdgeS004G000082P01AtanShifted
    q11EdgeS004G000082P01AtanIndex_exact q11EdgeS004G000082P01AtanRatio_exact q11EdgeS004G000082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P01AtanSeries.lo = N3.frac (5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09080abd2b082b3a
  have hBridge9 : q11EdgeS004G000082P01AtanSeries.hi = N3.frac (5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aadf24ea5419872b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5891405458912310215507634868277369218159335036132225703714077894446671799520937543533838978651844838771801792090194215286651738896838644781623141550126542971149 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G000082P01AtanSeries.lo) = N3.frac (4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5891405459052929387502047712706987009364830128310250838171052803104870753197092863447552015370712685299128846979455446556235214463417989291252637316283300486899 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G000082P01AtanSeries.hi) = N3.frac (4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P01AtanShifted.lo = N3.frac (4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aebdb45b69e01378
  have hBridge21 : q11EdgeS004G000082P01AtanShifted.hi = N3.frac (4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712f4facf68be5f2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G000082P01AtanSeries.lo) = q11EdgeS004G000082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G000082P01AtanSeries.hi) = q11EdgeS004G000082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c6e590f1cdc35e4 : q11EdgeS004G000082P01AtanPositive.lo = N3.frac (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b95cb93837171bf4 : q11EdgeS004G000082P01AtanPositive.hi = N3.frac (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P01AtanPositive_exact : atanP q11EdgeS004G000082P01AtanMagnitude = q11EdgeS004G000082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P01AtanMagnitude q11EdgeS004G000082P01AtanReduced q11EdgeS004G000082P01AtanShifted q11EdgeS004G000082P01AtanPositive
    q11EdgeS004G000082P01AtanReduced_exact q11EdgeS004G000082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P01AtanMagnitude = N3.frac (199758288170003278103) (58108735115000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58108735115000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108735114999999999 rfl
  have hInt7 : (1 : Int) * 58108735115000000000 < (199758288170003278103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141649553055003278102 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P01AtanShifted.lo = N3.frac (4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aebdb45b69e01378
  have hBridge24 : q11EdgeS004G000082P01AtanShifted.hi = N3.frac (4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712f4facf68be5f2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4174055653795935166123472011966999171395709400372539639528870571027604340842733171318512572035480937942954799171574543373532386464365119636694535289881565491401304131366129283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P01AtanShifted.hi) = N3.frac (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4174055653782524676821443579594886791766874216878673053613412214003110727996136555867393546860861714978173252206656745169250027540147075378585284676134541552622675104536097149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P01AtanShifted.lo) = N3.frac (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P01AtanPositive.lo = N3.frac (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c6e590f1cdc35e4
  have hBridge46 : q11EdgeS004G000082P01AtanPositive.hi = N3.frac (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b95cb93837171bf4
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P01AtanShifted.hi) = q11EdgeS004G000082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P01AtanShifted.lo) = q11EdgeS004G000082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P01AtanValue_exact : atanI q11EdgeS004G000082P01AtanArgument = q11EdgeS004G000082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P01AtanArgument q11EdgeS004G000082P01AtanMagnitude q11EdgeS004G000082P01AtanPositive q11EdgeS004G000082P01AtanValue
    q11EdgeS004G000082P01AtanMagnitude_exact q11EdgeS004G000082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P01AtanArgument = N3.frac (199758288170003278103) (58108735115000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58108735115000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58108735114999999999 rfl
  have hInt7 : (0 : Int) * 58108735115000000000 ≤ (199758288170003278103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199758288170003278103 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P01AtanPositive.lo = N3.frac (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c6e590f1cdc35e4
  have hBridge10 : q11EdgeS004G000082P01AtanPositive.hi = N3.frac (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b95cb93837171bf4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1415855759819 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10639394206373053099459205337536166668249772797917072820256882469438360074466691572698549063298823011212935213251260604281497037746078137737943222939003715272957197164899991552 rfl
  have hInt13 : (18987317324664561763849496615898399285533723413559386918358911755645012813341968481290093375664406413543722026826278551036696828995366975770409236688733378652083615600779882877 : Int) * 1099511627776 < ((1415855759819 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4105593786895117954015207651823753712910091298483912523970603498150674611438164959773141067583212264673233855401333735579522094364862615270775129587340476727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P01AtanPositive.lo) = N3.frac (1415855759819) 1099511627776 := root129_rdn_cert (1415855759819 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1415855759821 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10639395215912226572158920246957964428736826626711663406736866560135328932194116499233631862812502241190832278350327466903319464150016352881638495811344320413317128443444330495 rfl
  have hInt17 : (18987317324677972253225249988236852520429930662000053106180169433151511352909702526579157574268549919170862024445606525620410033262847991727823582963035106355905836390241635971 : Int) * 1099511627776 ≤ (1415855759821 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4105592777355944481315492742401955952423037469689321937490619407453705753710740033238058268069533034695336790302266872957699667960924400127079856714999871586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G000082P01AtanPositive.hi) = N3.frac (1415855759821) 1099511627776 := root129_rup_cert (1415855759821 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P01AtanValue.lo = N3.frac (1415855759819) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G000082P01AtanValue.hi = N3.frac (1415855759821) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1415855759819 : Int) * 1099511627776 = (1415855759819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P01AtanPositive.lo) = q11EdgeS004G000082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1415855759821 : Int) * 1099511627776 = (1415855759821 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P01AtanPositive.hi) = q11EdgeS004G000082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P01 : EV := ⟨⟨((92323987091 : Rat) / 1099511627776), ((92323987095 : Rat) / 1099511627776)⟩, ⟨((1473679400537 : Rat) / 2199023255552), ((1473679400539 : Rat) / 2199023255552)⟩, ⟨((1415855759819 : Rat) / 1099511627776), ((1415855759821 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G000082P01AtU_exact : edge q11EdgeS004G000082P01U q11EdgeS004G000082Y = q11EdgeS004G000082P01 := by
  refine q11Edge082_exact q11EdgeS004G000082P01U q11EdgeS004G000082Y q11EdgeS004G000082P01LogArgument q11EdgeS004G000082P01AtanArgument q11EdgeS004G000082P01LogValue q11EdgeS004G000082P01AtanValue q11EdgeS004G000082P01
    q11EdgeS004G000082P01LogArgument_exact q11EdgeS004G000082P01AtanArgument_exact q11EdgeS004G000082P01LogValue_exact q11EdgeS004G000082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P01U = N3.frac (199758288170003278103) (106438902951250422500) := rfl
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
  have hInt18 : (0 : Int) * 106438902951250422500 ≤ (199758288170003278103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199758288170003278103 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P01LogValue.lo = N3.frac (1473679400537) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082P01LogValue.hi = N3.frac (1473679400539) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1473679400537 : Int) * (2199023255552 : Int) = (1473679400537 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.lo) = N3.frac (1473679400537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1473679400539 : Int) * (2199023255552 : Int) = (1473679400539 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.hi) = N3.frac (1473679400539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P01AtanValue.lo = N3.frac (1415855759819) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G000082P01AtanValue.hi = N3.frac (1415855759821) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1473679400537 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-725343855015 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.lo) - (1 : Rat)) = N3.frac (-725343855015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (46812324577048416967033094144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199758288170003278103 : Int) * (-725343855015 : Int) * (46812324577048416967033094144000 : Int) = (-28978689362485489484883431247309 : Int) * 106438902951250422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.lo) - (1 : Rat))) = N3.frac (-28978689362485489484883431247309) (46812324577048416967033094144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (1415855759819 : Int) * (365721285758190757554946048 : Int) = (257104960338654160450578125 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P01AtanValue.lo) = N3.frac (257104960338654160450578125) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46812324577048416967033094144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (46812324577048416967033094144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-28978689362485489484883431247309 : Int) * 365721285758190757554946048 + (257104960338654160450578125 : Int) * 46812324577048416967033094144000) * (46812324577048416967033094144000 : Int) = (3930745560862243052790568752691 : Int) * 46812324577048416967033094144000 * 365721285758190757554946048 := rfl
  have hBridge57 : ((q11EdgeS004G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P01AtanValue.lo)) = N3.frac (3930745560862243052790568752691) (46812324577048416967033094144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1473679400539 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-725343855013 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.hi) - (1 : Rat)) = N3.frac (-725343855013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (106438902951250422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199758288170003278103 : Int) * (-725343855013 : Int) * (234061622885242084835165470720000 : Int) = (-144893446812027930848077149680339 : Int) * 106438902951250422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.hi) - (1 : Rat))) = N3.frac (-144893446812027930848077149680339) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (1415855759821 : Int) * (365721285758190757554946048 : Int) = (257104960339017340045046875 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P01AtanValue.hi) = N3.frac (257104960339017340045046875) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-144893446812027930848077149680339 : Int) * 365721285758190757554946048 + (257104960339017340045046875 : Int) * 234061622885242084835165470720000) * (234061622885242084835165470720000 : Int) = (19653727804943166780752850319661 : Int) * 234061622885242084835165470720000 * 365721285758190757554946048 := rfl
  have hBridge77 : ((q11EdgeS004G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P01AtanValue.hi)) = N3.frac (19653727804943166780752850319661) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46812324577048416967033094144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (92323987091 : Int) * 46812324577048416967033094144000 ≤ (3930745560862243052790568752691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45810854125956992171679695241216 rfl
  have hInt80 : (3930745560862243052790568752691 : Int) * 1099511627776 < ((92323987091 : Int)+1) * 46812324577048416967033094144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001470451091424795353398902783 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P01AtanValue.lo))) = N3.frac (92323987091) 1099511627776 := root129_rdn_cert (92323987091 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234061622885242084835165470720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((92323987095 : Int)-1) * 234061622885242084835165470720000 < (19653727804943166780752850319661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221707442886346125614433158823935 rfl
  have hInt84 : (19653727804943166780752850319661 : Int) * 1099511627776 ≤ (92323987095 : Int) * 234061622885242084835165470720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12354179998895959220732311896064 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P01AtanValue.hi))) = N3.frac (92323987095) 1099511627776 := root129_rup_cert (92323987095 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P01.g.lo = N3.frac (92323987091) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (92323987091 : Int) * 1099511627776 = (92323987091 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P01AtanValue.lo))) = q11EdgeS004G000082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P01.g.hi = N3.frac (92323987095) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (92323987095 : Int) * 1099511627776 = (92323987095 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P01AtanValue.hi))) = q11EdgeS004G000082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P01.l.lo = N3.frac (1473679400537) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1473679400537 : Int) * 2199023255552 = (1473679400537 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.lo) = q11EdgeS004G000082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P01.l.hi = N3.frac (1473679400539) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1473679400539 : Int) * 2199023255552 = (1473679400539 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P01LogValue.hi) = q11EdgeS004G000082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P01.a.lo = N3.frac (1415855759819) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1415855759819 : Int) * 1099511627776 = (1415855759819 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G000082P01AtanValue.lo = q11EdgeS004G000082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P01.a.hi = N3.frac (1415855759821) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1415855759821 : Int) * 1099511627776 = (1415855759821 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G000082P01AtanValue.hi = q11EdgeS004G000082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P01_exact : edge (q11EdgeS004G000082X - pinnedEdge 1) q11EdgeS004G000082Y = q11EdgeS004G000082P01 := by
  rw [q11EdgeS004G000082P01U_exact]
  exact q11EdgeS004G000082P01AtU_exact

end Li2Lean.P0.Q11Data
end
