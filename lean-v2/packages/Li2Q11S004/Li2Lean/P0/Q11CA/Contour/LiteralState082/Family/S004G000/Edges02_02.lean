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
def q11EdgeS004G000082P02U : Rat := ((372906850602193950581 : Rat) / 212877805902500845000)
def q11EdgeS004G000082P02LogArgument : Rat := ((152566019612707935015970313816351870237561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082P02AtanArgument : Rat := ((372906850602193950581 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082P02U_exact : q11EdgeS004G000082X - pinnedEdge 2 = q11EdgeS004G000082P02U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (16 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (372906850602193950581 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 2) = N3.frac (372906850602193950581) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P02U = N3.frac (372906850602193950581) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (372906850602193950581 : Int) * 212877805902500845000 = (372906850602193950581 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 2) = q11EdgeS004G000082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P02LogArgument_exact : q11EdgeS004G000082P02U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P02LogArgument := by
  have hBridge1 : q11EdgeS004G000082P02U = N3.frac (372906850602193950581) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (372906850602193950581 : Int) * (372906850602193950581 : Int) * (45316960245862823602998225225714025000000 : Int) = (139059519226046998763070313816351870237561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082P02U * q11EdgeS004G000082P02U) = N3.frac (139059519226046998763070313816351870237561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02U ^ 2) = (q11EdgeS004G000082P02U * q11EdgeS004G000082P02U) := pow_two q11EdgeS004G000082P02U
  have hBridge8 : (q11EdgeS004G000082P02U ^ 2) = N3.frac (139059519226046998763070313816351870237561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((139059519226046998763070313816351870237561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (152566019612707935015970313816351870237561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P02U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (152566019612707935015970313816351870237561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P02LogArgument = N3.frac (152566019612707935015970313816351870237561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152566019612707935015970313816351870237561 : Int) * 45316960245862823602998225225714025000000 = (152566019612707935015970313816351870237561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082P02U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P02AtanArgument_exact : q11EdgeS004G000082P02U / q11EdgeS004G000082Y = q11EdgeS004G000082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P02U = N3.frac (372906850602193950581) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (372906850602193950581 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (372906850602193950581 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P02U / q11EdgeS004G000082Y) = N3.frac (372906850602193950581) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P02AtanArgument = N3.frac (372906850602193950581) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (372906850602193950581 : Int) * 116217470230000000000 = (372906850602193950581 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P02U / q11EdgeS004G000082Y) = q11EdgeS004G000082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P02LogK : Int := 2
def q11EdgeS004G000082P02LogDown : Rat := ((925415736501 : Rat) / 1099511627776)
def q11EdgeS004G000082P02LogUp : Rat := ((462707868251 : Rat) / 549755813888)
def q11EdgeS004G000082P02LogY : Rat := ((-174095891275 : Rat) / 2024927364277)
theorem q11EdgeS004G000082P02LogK_exact : logRed q11EdgeS004G000082P02LogArgument = q11EdgeS004G000082P02LogK := by
  have hBridge1 : q11EdgeS004G000082P02LogArgument = N3.frac (152566019612707935015970313816351870237561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8111874764791105323374198177732330660041 : Int) * 152566019612707935015970313816351870237561 + (-27309785072663512117409551514171133258184 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P02LogArgument.num = (152566019612707935015970313816351870237561 : Int) ∧ q11EdgeS004G000082P02LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (8111874764791105323374198177732330660041) (-27309785072663512117409551514171133258184) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 152566019612707935015970313816351870237561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (152566019612707935015970313816351870237561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 152566019612707935015970313816351870237561 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (90633920491725647205996450451428050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152566019612707935015970313816351870237561 : Int) * 1 * (90633920491725647205996450451428050000000 : Int) = (152566019612707935015970313816351870237561 : Int) * 45316960245862823602998225225714025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P02LogArgument / pow2z (1 : Int)) = N3.frac (152566019612707935015970313816351870237561) (90633920491725647205996450451428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (90633920491725647205996450451428050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90633920491725647205996450451428049999999 rfl
  have hInt41 : (4 : Int) * 90633920491725647205996450451428050000000 < (152566019612707935015970313816351870237561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95162376871221216223925139643343410712682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 152566019612707935015970313816351870237561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082P02LogArgument (1) he hBridge42
theorem q11EdgeS004G000082P02LogDown_exact : rdn (q11EdgeS004G000082P02LogArgument / pow2z q11EdgeS004G000082P02LogK) = q11EdgeS004G000082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogArgument = N3.frac (152566019612707935015970313816351870237561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (181267840983451294411992900902856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152566019612707935015970313816351870237561 : Int) * 1 * (181267840983451294411992900902856100000000 : Int) = (152566019612707935015970313816351870237561 : Int) * 45316960245862823602998225225714025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P02LogArgument / pow2z q11EdgeS004G000082P02LogK) = N3.frac (152566019612707935015970313816351870237561) (181267840983451294411992900902856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (181267840983451294411992900902856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (925415736501 : Int) * 181267840983451294411992900902856100000000 ≤ (152566019612707935015970313816351870237561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26910953544952184110501934962116826094336 rfl
  have hInt18 : (152566019612707935015970313816351870237561 : Int) * 1099511627776 < ((925415736501 : Int)+1) * 181267840983451294411992900902856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154356887438499110301490965940739273905663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P02LogArgument / pow2z q11EdgeS004G000082P02LogK)) = N3.frac (925415736501) 1099511627776 := root129_rdn_cert (925415736501 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P02LogDown = N3.frac (925415736501) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (925415736501 : Int) * 1099511627776 = (925415736501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P02LogArgument / pow2z q11EdgeS004G000082P02LogK)) = q11EdgeS004G000082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P02LogUp_exact : rup (q11EdgeS004G000082P02LogArgument / pow2z q11EdgeS004G000082P02LogK) = q11EdgeS004G000082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogArgument = N3.frac (152566019612707935015970313816351870237561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (181267840983451294411992900902856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152566019612707935015970313816351870237561 : Int) * 1 * (181267840983451294411992900902856100000000 : Int) = (152566019612707935015970313816351870237561 : Int) * 45316960245862823602998225225714025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P02LogArgument / pow2z q11EdgeS004G000082P02LogK) = N3.frac (152566019612707935015970313816351870237561) (181267840983451294411992900902856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (181267840983451294411992900902856100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((925415736502 : Int)-1) * 181267840983451294411992900902856100000000 < (152566019612707935015970313816351870237561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26910953544952184110501934962116826094335 rfl
  have hInt18 : (152566019612707935015970313816351870237561 : Int) * 1099511627776 ≤ (925415736502 : Int) * 181267840983451294411992900902856100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154356887438499110301490965940739273905664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P02LogArgument / pow2z q11EdgeS004G000082P02LogK)) = N3.frac (925415736502) 1099511627776 := root129_rup_cert (925415736502 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P02LogUp = N3.frac (462707868251) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (925415736502 : Int) * 549755813888 = (462707868251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P02LogArgument / pow2z q11EdgeS004G000082P02LogK)) = q11EdgeS004G000082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P02LogY_exact : logCoordinate q11EdgeS004G000082P02LogDown = q11EdgeS004G000082P02LogY := by
  have hBridge1 : q11EdgeS004G000082P02LogDown = N3.frac (925415736501) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((925415736501 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-174095891275 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P02LogDown - (1 : Rat)) = N3.frac (-174095891275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((925415736501 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2024927364277 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P02LogDown + (1 : Rat)) = N3.frac (2024927364277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-174095891275 : Int) * 1099511627776 * (2024927364277 : Int) = (-174095891275 : Int) * 1099511627776 * (2024927364277 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P02LogDown - (1 : Rat)) / (q11EdgeS004G000082P02LogDown + (1 : Rat))) = N3.frac (-174095891275) (2024927364277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P02LogDown = ((q11EdgeS004G000082P02LogDown - (1 : Rat)) / (q11EdgeS004G000082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P02LogDown = N3.frac (-174095891275) (2024927364277) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt23 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-174095891275 : Int) * 2024927364277 = (-174095891275 : Int) * 2024927364277 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P02LogDown = q11EdgeS004G000082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P02LogH0 : Rat := ((805195360067533848591252841010098715482653617882035622331523024366959371788034292963704050527304618771650855138094615422191132 : Rat) / 803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757)
def q11EdgeS004G000082P02LogH1 : Rat := ((65587286790918228813914161479485276511507461678874106614848734767381262734828081166984132200162923111 : Rat) / 195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333)
def q11EdgeS004G000082P02LogH2 : Rat := ((48027518320152747717400339100191139879215572601815326258162085808558262918752 : Rat) / 238869078986899932011419664576297914620562741508306531369155642784586027734385)
def q11EdgeS004G000082P02LogH3 : Rat := ((1674085897762172428417117363155995592828778737524159 : Rat) / 11651210053803125284635822669714872649673888478696613)
def q11EdgeS004G000082P02LogH4 : Rat := ((45376423550805310403190644 : Rat) / 405932752229182027317540171)
def q11EdgeS004G000082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P02LogP1 : Rat := ((30309379358836621125625 : Rat) / 4100330830597798255732729)
def q11EdgeS004G000082P02LogP2 : Rat := ((918658477117871426315670134605342042031640625 : Rat) / 16812712920350830136559628672027233260712681787441)
def q11EdgeS004G000082P02LogP3 : Rat := ((27843968284176696630861492268232475759873093266591865991552978515625 : Rat) / 68937685133304453682949398146117724277218684417981682934821253328884856489)
def q11EdgeS004G000082P02LogP4 : Rat := ((843933397580526698975836167323547486716448786053453848590924744518224065096313629150390625 : Rat) / 282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481)
def q11EdgeS004G000082P02LogP5 : Rat := ((25579097500860075581742439369143693890198124176977567481678137197859211913367558758931757869469547367095947265625 : Rat) / 1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649)
def q11EdgeS004G000082P02LogP6 : Rat := ((775286569810237775427225314326510354055288055534792612461433874001581919063596526926055297092810172669176716998109984457492828369140625 : Rat) / 4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121)
theorem q11EdgeS004G000082P02LogH6_exact : hsum (q11EdgeS004G000082P02LogY ^ 2) 6 0 = q11EdgeS004G000082P02LogH6 := by
  have hBridge1 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt2 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge6 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge8 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P02LogH5_exact : hsum (q11EdgeS004G000082P02LogY ^ 2) 5 1 = q11EdgeS004G000082P02LogH5 := by
  have hBridge1 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt2 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge6 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge8 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30309379358836621125625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4100330830597798255732729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH6)) = q11EdgeS004G000082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 5 0 q11EdgeS004G000082P02LogH6 q11EdgeS004G000082P02LogH5 q11EdgeS004G000082P02LogH6_exact hBridge32
theorem q11EdgeS004G000082P02LogH4_exact : hsum (q11EdgeS004G000082P02LogY ^ 2) 4 2 = q11EdgeS004G000082P02LogH4 := by
  have hBridge1 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt2 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge6 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge8 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogH4 = N3.frac (45376423550805310403190644) (405932752229182027317540171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45103639136575780813060019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30309379358836621125625 : Int) * (1 : Int) * (45103639136575780813060019 : Int) = (30309379358836621125625 : Int) * 4100330830597798255732729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH5) = N3.frac (30309379358836621125625) (45103639136575780813060019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45103639136575780813060019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (405932752229182027317540171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45103639136575780813060019 + (30309379358836621125625 : Int) * 9) * (405932752229182027317540171 : Int) = (45376423550805310403190644 : Int) * 9 * 45103639136575780813060019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH5)) = N3.frac (45376423550805310403190644) (405932752229182027317540171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405932752229182027317540171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (405932752229182027317540171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45376423550805310403190644 : Int) * 405932752229182027317540171 = (45376423550805310403190644 : Int) * 405932752229182027317540171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH5)) = q11EdgeS004G000082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 4 1 q11EdgeS004G000082P02LogH5 q11EdgeS004G000082P02LogH4 q11EdgeS004G000082P02LogH5_exact hBridge32
theorem q11EdgeS004G000082P02LogH3_exact : hsum (q11EdgeS004G000082P02LogY ^ 2) 3 3 = q11EdgeS004G000082P02LogH3 := by
  have hBridge1 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt2 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge6 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge8 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogH3 = N3.frac (1674085897762172428417117363155995592828778737524159) (11651210053803125284635822669714872649673888478696613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P02LogH4 = N3.frac (45376423550805310403190644) (405932752229182027317540171) := rfl
  have hInt19 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (405932752229182027317540171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1664458579114732183519403238530696092810555496956659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30309379358836621125625 : Int) * (45376423550805310403190644 : Int) * (1664458579114732183519403238530696092810555496956659 : Int) = (1375331235348606413959160660757071431174748652500 : Int) * 4100330830597798255732729 * 405932752229182027317540171 := rfl
  have hBridge23 : ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH4) = N3.frac (1375331235348606413959160660757071431174748652500) (1664458579114732183519403238530696092810555496956659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1664458579114732183519403238530696092810555496956659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11651210053803125284635822669714872649673888478696613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1664458579114732183519403238530696092810555496956659 + (1375331235348606413959160660757071431174748652500 : Int) * 7) * (11651210053803125284635822669714872649673888478696613 : Int) = (1674085897762172428417117363155995592828778737524159 : Int) * 7 * 1664458579114732183519403238530696092810555496956659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH4)) = N3.frac (1674085897762172428417117363155995592828778737524159) (11651210053803125284635822669714872649673888478696613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11651210053803125284635822669714872649673888478696613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11651210053803125284635822669714872649673888478696613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1674085897762172428417117363155995592828778737524159 : Int) * 11651210053803125284635822669714872649673888478696613 = (1674085897762172428417117363155995592828778737524159 : Int) * 11651210053803125284635822669714872649673888478696613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH4)) = q11EdgeS004G000082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 3 2 q11EdgeS004G000082P02LogH4 q11EdgeS004G000082P02LogH3 q11EdgeS004G000082P02LogH4_exact hBridge32
theorem q11EdgeS004G000082P02LogH2_exact : hsum (q11EdgeS004G000082P02LogY ^ 2) 2 4 = q11EdgeS004G000082P02LogH2 := by
  have hBridge1 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt2 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge6 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge8 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogH2 = N3.frac (48027518320152747717400339100191139879215572601815326258162085808558262918752) (238869078986899932011419664576297914620562741508306531369155642784586027734385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P02LogH3 = N3.frac (1674085897762172428417117363155995592828778737524159) (11651210053803125284635822669714872649673888478696613) := rfl
  have hInt19 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11651210053803125284635822669714872649673888478696613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47773815797379986402283932915259582924112548301661306273831128556917205546877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30309379358836621125625 : Int) * (1674085897762172428417117363155995592828778737524159 : Int) * (47773815797379986402283932915259582924112548301661306273831128556917205546877 : Int) = (50740504554552263023281236986311391020604860030803996866191450328211474375 : Int) * 4100330830597798255732729 * 11651210053803125284635822669714872649673888478696613 := rfl
  have hBridge23 : ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH3) = N3.frac (50740504554552263023281236986311391020604860030803996866191450328211474375) (47773815797379986402283932915259582924112548301661306273831128556917205546877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47773815797379986402283932915259582924112548301661306273831128556917205546877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (238869078986899932011419664576297914620562741508306531369155642784586027734385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47773815797379986402283932915259582924112548301661306273831128556917205546877 + (50740504554552263023281236986311391020604860030803996866191450328211474375 : Int) * 5) * (238869078986899932011419664576297914620562741508306531369155642784586027734385 : Int) = (48027518320152747717400339100191139879215572601815326258162085808558262918752 : Int) * 5 * 47773815797379986402283932915259582924112548301661306273831128556917205546877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH3)) = N3.frac (48027518320152747717400339100191139879215572601815326258162085808558262918752) (238869078986899932011419664576297914620562741508306531369155642784586027734385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238869078986899932011419664576297914620562741508306531369155642784586027734385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238869078986899932011419664576297914620562741508306531369155642784586027734385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48027518320152747717400339100191139879215572601815326258162085808558262918752 : Int) * 238869078986899932011419664576297914620562741508306531369155642784586027734385 = (48027518320152747717400339100191139879215572601815326258162085808558262918752 : Int) * 238869078986899932011419664576297914620562741508306531369155642784586027734385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH3)) = q11EdgeS004G000082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 2 3 q11EdgeS004G000082P02LogH3 q11EdgeS004G000082P02LogH2 q11EdgeS004G000082P02LogH3_exact hBridge32
theorem q11EdgeS004G000082P02LogH1_exact : hsum (q11EdgeS004G000082P02LogY ^ 2) 1 5 = q11EdgeS004G000082P02LogH1 := by
  have hBridge1 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt2 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge6 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge8 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogH1 = N3.frac (65587286790918228813914161479485276511507461678874106614848734767381262734828081166984132200162923111) (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P02LogH2 = N3.frac (48027518320152747717400339100191139879215572601815326258162085808558262918752) (238869078986899932011419664576297914620562741508306531369155642784586027734385) := rfl
  have hInt19 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238869078986899932011419664576297914620562741508306531369155642784586027734385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30309379358836621125625 : Int) * (48027518320152747717400339100191139879215572601815326258162085808558262918752 : Int) * (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 : Int) = (291136854485797072702147391252560350001269140109602592381866590159324147484562510420539399232044000 : Int) * 4100330830597798255732729 * 238869078986899932011419664576297914620562741508306531369155642784586027734385 := rfl
  have hBridge23 : ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH2) = N3.frac (291136854485797072702147391252560350001269140109602592381866590159324147484562510420539399232044000) (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 + (291136854485797072702147391252560350001269140109602592381866590159324147484562510420539399232044000 : Int) * 3) * (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 : Int) = (65587286790918228813914161479485276511507461678874106614848734767381262734828081166984132200162923111 : Int) * 3 * 195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH2)) = N3.frac (65587286790918228813914161479485276511507461678874106614848734767381262734828081166984132200162923111) (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65587286790918228813914161479485276511507461678874106614848734767381262734828081166984132200162923111 : Int) * 195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 = (65587286790918228813914161479485276511507461678874106614848734767381262734828081166984132200162923111 : Int) * 195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH2)) = q11EdgeS004G000082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 1 4 q11EdgeS004G000082P02LogH2 q11EdgeS004G000082P02LogH1 q11EdgeS004G000082P02LogH2_exact hBridge32
theorem q11EdgeS004G000082P02LogH0_exact : hsum (q11EdgeS004G000082P02LogY ^ 2) 0 6 = q11EdgeS004G000082P02LogH0 := by
  have hBridge1 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt2 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge6 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge8 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P02LogH0 = N3.frac (805195360067533848591252841010098715482653617882035622331523024366959371788034292963704050527304618771650855138094615422191132) (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P02LogH1 = N3.frac (65587286790918228813914161479485276511507461678874106614848734767381262734828081166984132200162923111) (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333) := rfl
  have hInt19 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30309379358836621125625 : Int) * (65587286790918228813914161479485276511507461678874106614848734767381262734828081166984132200162923111 : Int) * (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 : Int) = (1987909956462754735980078411747817954801901495853314617568153705209663583271166455564083142777942354245298655279515146819375 : Int) * 4100330830597798255732729 * 195888449809297295223636042264698148484518577616293512067400604531665815762030555969690778402792637333 := rfl
  have hBridge23 : ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH1) = N3.frac (1987909956462754735980078411747817954801901495853314617568153705209663583271166455564083142777942354245298655279515146819375) (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 + (1987909956462754735980078411747817954801901495853314617568153705209663583271166455564083142777942354245298655279515146819375 : Int) * 1) * (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 : Int) = (805195360067533848591252841010098715482653617882035622331523024366959371788034292963704050527304618771650855138094615422191132 : Int) * 1 * 803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH1)) = N3.frac (805195360067533848591252841010098715482653617882035622331523024366959371788034292963704050527304618771650855138094615422191132) (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (805195360067533848591252841010098715482653617882035622331523024366959371788034292963704050527304618771650855138094615422191132 : Int) * 803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 = (805195360067533848591252841010098715482653617882035622331523024366959371788034292963704050527304618771650855138094615422191132 : Int) * 803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P02LogY ^ 2) * q11EdgeS004G000082P02LogH1)) = q11EdgeS004G000082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 0 5 q11EdgeS004G000082P02LogH1 q11EdgeS004G000082P02LogH0 q11EdgeS004G000082P02LogH1_exact hBridge32
theorem q11EdgeS004G000082P02LogP0_exact : (q11EdgeS004G000082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P02LogP0 := by
  have hBridge1 : q11EdgeS004G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P02LogP1_exact : (q11EdgeS004G000082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P02LogP1 := by
  have hBridge1 : q11EdgeS004G000082P02LogP1 = N3.frac (30309379358836621125625) (4100330830597798255732729) := rfl
  have hBridge2 : q11EdgeS004G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt4 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge8 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge10 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30309379358836621125625 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 1 * 4100330830597798255732729 := rfl
  have hBridge15 : (q11EdgeS004G000082P02LogP0 * (q11EdgeS004G000082P02LogY ^ 2)) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30309379358836621125625 : Int) * 4100330830597798255732729 = (30309379358836621125625 : Int) * 4100330830597798255732729 := rfl
  have hBridge19 : (q11EdgeS004G000082P02LogP0 * (q11EdgeS004G000082P02LogY ^ 2)) = q11EdgeS004G000082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 0 q11EdgeS004G000082P02LogP0 q11EdgeS004G000082P02LogP1 q11EdgeS004G000082P02LogP0_exact hBridge19
theorem q11EdgeS004G000082P02LogP2_exact : (q11EdgeS004G000082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P02LogP2 := by
  have hBridge1 : q11EdgeS004G000082P02LogP2 = N3.frac (918658477117871426315670134605342042031640625) (16812712920350830136559628672027233260712681787441) := rfl
  have hBridge2 : q11EdgeS004G000082P02LogP1 = N3.frac (30309379358836621125625) (4100330830597798255732729) := rfl
  have hBridge3 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt4 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge8 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge10 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge9.trans hBridge8
  have hInt11 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16812712920350830136559628672027233260712681787441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30309379358836621125625 : Int) * (30309379358836621125625 : Int) * (16812712920350830136559628672027233260712681787441 : Int) = (918658477117871426315670134605342042031640625 : Int) * 4100330830597798255732729 * 4100330830597798255732729 := rfl
  have hBridge15 : (q11EdgeS004G000082P02LogP1 * (q11EdgeS004G000082P02LogY ^ 2)) = N3.frac (918658477117871426315670134605342042031640625) (16812712920350830136559628672027233260712681787441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16812712920350830136559628672027233260712681787441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16812712920350830136559628672027233260712681787441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (918658477117871426315670134605342042031640625 : Int) * 16812712920350830136559628672027233260712681787441 = (918658477117871426315670134605342042031640625 : Int) * 16812712920350830136559628672027233260712681787441 := rfl
  have hBridge19 : (q11EdgeS004G000082P02LogP1 * (q11EdgeS004G000082P02LogY ^ 2)) = q11EdgeS004G000082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 1 q11EdgeS004G000082P02LogP1 q11EdgeS004G000082P02LogP2 q11EdgeS004G000082P02LogP1_exact hBridge19
theorem q11EdgeS004G000082P02LogP3_exact : (q11EdgeS004G000082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P02LogP3 := by
  have hBridge1 : q11EdgeS004G000082P02LogP3 = N3.frac (27843968284176696630861492268232475759873093266591865991552978515625) (68937685133304453682949398146117724277218684417981682934821253328884856489) := rfl
  have hBridge2 : q11EdgeS004G000082P02LogP2 = N3.frac (918658477117871426315670134605342042031640625) (16812712920350830136559628672027233260712681787441) := rfl
  have hBridge3 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt4 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge8 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge10 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge9.trans hBridge8
  have hInt11 : (16812712920350830136559628672027233260712681787441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68937685133304453682949398146117724277218684417981682934821253328884856489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918658477117871426315670134605342042031640625 : Int) * (30309379358836621125625 : Int) * (68937685133304453682949398146117724277218684417981682934821253328884856489 : Int) = (27843968284176696630861492268232475759873093266591865991552978515625 : Int) * 16812712920350830136559628672027233260712681787441 * 4100330830597798255732729 := rfl
  have hBridge15 : (q11EdgeS004G000082P02LogP2 * (q11EdgeS004G000082P02LogY ^ 2)) = N3.frac (27843968284176696630861492268232475759873093266591865991552978515625) (68937685133304453682949398146117724277218684417981682934821253328884856489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68937685133304453682949398146117724277218684417981682934821253328884856489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68937685133304453682949398146117724277218684417981682934821253328884856489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27843968284176696630861492268232475759873093266591865991552978515625 : Int) * 68937685133304453682949398146117724277218684417981682934821253328884856489 = (27843968284176696630861492268232475759873093266591865991552978515625 : Int) * 68937685133304453682949398146117724277218684417981682934821253328884856489 := rfl
  have hBridge19 : (q11EdgeS004G000082P02LogP2 * (q11EdgeS004G000082P02LogY ^ 2)) = q11EdgeS004G000082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 2 q11EdgeS004G000082P02LogP2 q11EdgeS004G000082P02LogP3 q11EdgeS004G000082P02LogP2_exact hBridge19
theorem q11EdgeS004G000082P02LogP4_exact : (q11EdgeS004G000082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P02LogP4 := by
  have hBridge1 : q11EdgeS004G000082P02LogP4 = N3.frac (843933397580526698975836167323547486716448786053453848590924744518224065096313629150390625) (282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481) := rfl
  have hBridge2 : q11EdgeS004G000082P02LogP3 = N3.frac (27843968284176696630861492268232475759873093266591865991552978515625) (68937685133304453682949398146117724277218684417981682934821253328884856489) := rfl
  have hBridge3 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt4 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge8 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge10 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge9.trans hBridge8
  have hInt11 : (68937685133304453682949398146117724277218684417981682934821253328884856489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27843968284176696630861492268232475759873093266591865991552978515625 : Int) * (30309379358836621125625 : Int) * (282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481 : Int) = (843933397580526698975836167323547486716448786053453848590924744518224065096313629150390625 : Int) * 68937685133304453682949398146117724277218684417981682934821253328884856489 * 4100330830597798255732729 := rfl
  have hBridge15 : (q11EdgeS004G000082P02LogP3 * (q11EdgeS004G000082P02LogY ^ 2)) = N3.frac (843933397580526698975836167323547486716448786053453848590924744518224065096313629150390625) (282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (843933397580526698975836167323547486716448786053453848590924744518224065096313629150390625 : Int) * 282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481 = (843933397580526698975836167323547486716448786053453848590924744518224065096313629150390625 : Int) * 282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481 := rfl
  have hBridge19 : (q11EdgeS004G000082P02LogP3 * (q11EdgeS004G000082P02LogY ^ 2)) = q11EdgeS004G000082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 3 q11EdgeS004G000082P02LogP3 q11EdgeS004G000082P02LogP4 q11EdgeS004G000082P02LogP3_exact hBridge19
theorem q11EdgeS004G000082P02LogP5_exact : (q11EdgeS004G000082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P02LogP5 := by
  have hBridge1 : q11EdgeS004G000082P02LogP5 = N3.frac (25579097500860075581742439369143693890198124176977567481678137197859211913367558758931757869469547367095947265625) (1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649) := rfl
  have hBridge2 : q11EdgeS004G000082P02LogP4 = N3.frac (843933397580526698975836167323547486716448786053453848590924744518224065096313629150390625) (282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481) := rfl
  have hBridge3 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt4 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge8 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge10 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge9.trans hBridge8
  have hInt11 : (282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (843933397580526698975836167323547486716448786053453848590924744518224065096313629150390625 : Int) * (30309379358836621125625 : Int) * (1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649 : Int) = (25579097500860075581742439369143693890198124176977567481678137197859211913367558758931757869469547367095947265625 : Int) * 282667315742131739139445948433907862171022478522790060703319775658969431114041206305470098705328481 * 4100330830597798255732729 := rfl
  have hBridge15 : (q11EdgeS004G000082P02LogP4 * (q11EdgeS004G000082P02LogY ^ 2)) = N3.frac (25579097500860075581742439369143693890198124176977567481678137197859211913367558758931757869469547367095947265625) (1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25579097500860075581742439369143693890198124176977567481678137197859211913367558758931757869469547367095947265625 : Int) * 1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649 = (25579097500860075581742439369143693890198124176977567481678137197859211913367558758931757869469547367095947265625 : Int) * 1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649 := rfl
  have hBridge19 : (q11EdgeS004G000082P02LogP4 * (q11EdgeS004G000082P02LogY ^ 2)) = q11EdgeS004G000082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 4 q11EdgeS004G000082P02LogP4 q11EdgeS004G000082P02LogP5 q11EdgeS004G000082P02LogP4_exact hBridge19
theorem q11EdgeS004G000082P02LogP6_exact : (q11EdgeS004G000082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P02LogP6 := by
  have hBridge1 : q11EdgeS004G000082P02LogP6 = N3.frac (775286569810237775427225314326510354055288055534792612461433874001581919063596526926055297092810172669176716998109984457492828369140625) (4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121) := rfl
  have hBridge2 : q11EdgeS004G000082P02LogP5 = N3.frac (25579097500860075581742439369143693890198124176977567481678137197859211913367558758931757869469547367095947265625) (1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649) := rfl
  have hBridge3 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hInt4 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge8 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge10 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge9.trans hBridge8
  have hInt11 : (1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25579097500860075581742439369143693890198124176977567481678137197859211913367558758931757869469547367095947265625 : Int) * (30309379358836621125625 : Int) * (4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121 : Int) = (775286569810237775427225314326510354055288055534792612461433874001581919063596526926055297092810172669176716998109984457492828369140625 : Int) * 1159029509539785128218286814716235061367751394496655566686803565168469997409470601021846994782866776937093155097857287554649 * 4100330830597798255732729 := rfl
  have hBridge15 : (q11EdgeS004G000082P02LogP5 * (q11EdgeS004G000082P02LogY ^ 2)) = N3.frac (775286569810237775427225314326510354055288055534792612461433874001581919063596526926055297092810172669176716998109984457492828369140625) (4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (775286569810237775427225314326510354055288055534792612461433874001581919063596526926055297092810172669176716998109984457492828369140625 : Int) * 4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121 = (775286569810237775427225314326510354055288055534792612461433874001581919063596526926055297092810172669176716998109984457492828369140625 : Int) * 4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121 := rfl
  have hBridge19 : (q11EdgeS004G000082P02LogP5 * (q11EdgeS004G000082P02LogY ^ 2)) = q11EdgeS004G000082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02LogY ^ 2) 5 q11EdgeS004G000082P02LogP5 q11EdgeS004G000082P02LogP6 q11EdgeS004G000082P02LogP5_exact hBridge19
def q11EdgeS004G000082P02LogPositive : QI := ⟨((1334714819899 : Rat) / 1099511627776), ((667357409951 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082P02LogPositive_exact : logPos q11EdgeS004G000082P02LogArgument q11EdgeS004G000082P02LogK = q11EdgeS004G000082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P02LogArgument q11EdgeS004G000082P02LogK q11EdgeS004G000082P02LogDown q11EdgeS004G000082P02LogUp q11EdgeS004G000082P02LogY q11EdgeS004G000082P02LogH0 q11EdgeS004G000082P02LogP6 q11EdgeS004G000082P02LogPositive
    q11EdgeS004G000082P02LogDown_exact q11EdgeS004G000082P02LogUp_exact q11EdgeS004G000082P02LogY_exact q11EdgeS004G000082P02LogH0_exact q11EdgeS004G000082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P02LogDown = N3.frac (925415736501) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P02LogUp = N3.frac (462707868251) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G000082P02LogY = N3.frac (-174095891275) (2024927364277) := rfl
  have hBridge7 : q11EdgeS004G000082P02LogH0 = N3.frac (805195360067533848591252841010098715482653617882035622331523024366959371788034292963704050527304618771650855138094615422191132) (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757) := rfl
  have hBridge8 : q11EdgeS004G000082P02LogP6 = N3.frac (775286569810237775427225314326510354055288055534792612461433874001581919063596526926055297092810172669176716998109984457492828369140625) (4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (925415736501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925415736500 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2024927364277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2024927364276 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-174095891275 : Int) * 1 < (0 : Int) * 2024927364277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174095891274 rfl
  have hBridge16 : q11EdgeS004G000082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082P02LogY) = N3.frac (174095891275) (2024927364277) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174095891275) (2024927364277))
  have hInt18 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-174095891275 : Int) * (805195360067533848591252841010098715482653617882035622331523024366959371788034292963704050527304618771650855138094615422191132 : Int) * (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 : Int) = (-140181203861451849561725066524529007147685223407276269481105794455349334493151920613780517901878731328474651328382495277204725538941173300 : Int) * 2024927364277 * 803207450111071093855272762598350897527851716386182307713954870661749708204763126508139967384526676417405556482815100275371757 := rfl
  have hBridge22 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0) = N3.frac (-140181203861451849561725066524529007147685223407276269481105794455349334493151920613780517901878731328474651328382495277204725538941173300) (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-140181203861451849561725066524529007147685223407276269481105794455349334493151920613780517901878731328474651328382495277204725538941173300 : Int) * (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 : Int) = (-280362407722903699123450133049058014295370446814552538962211588910698668986303841227561035803757462656949302656764990554409451077882346600 : Int) * 1 * 1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) = N3.frac (-280362407722903699123450133049058014295370446814552538962211588910698668986303841227561035803757462656949302656764990554409451077882346600) (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9623273779533844219113952731668675736021810883208969834542766769760519494038387095329679867683091446937124935334184444298635259362423288851019524386818096816517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174095891275 : Int) * (775286569810237775427225314326510354055288055534792612461433874001581919063596526926055297092810172669176716998109984457492828369140625 : Int) * (9623273779533844219113952731668675736021810883208969834542766769760519494038387095329679867683091446937124935334184444298635259362423288851019524386818096816517 : Int) = (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875 : Int) * 2024927364277 * 4752404431538625891954588332382896657794263729945801049161870025053738913816417474322072634747543135632224824220439626588785375709570261790125407121 := rfl
  have hBridge32 : ((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) = N3.frac (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875) (9623273779533844219113952731668675736021810883208969834542766769760519494038387095329679867683091446937124935334184444298635259362423288851019524386818096816517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2024927364277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-174095891275 : Int) * (-174095891275 : Int) * (4100330830597798255732729 : Int) = (30309379358836621125625 : Int) * 2024927364277 * 2024927364277 := rfl
  have hBridge37 : (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) = N3.frac (30309379358836621125625) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082P02LogY ^ 2) = (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogY) := pow_two q11EdgeS004G000082P02LogY
  have hBridge39 : (q11EdgeS004G000082P02LogY ^ 2) = N3.frac (30309379358836621125625) (4100330830597798255732729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4100330830597798255732729 - (30309379358836621125625 : Int) * 1) * (4100330830597798255732729 : Int) = (4070021451238961634607104 : Int) * 1 * 4100330830597798255732729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2)) = N3.frac (4070021451238961634607104) (4100330830597798255732729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9623273779533844219113952731668675736021810883208969834542766769760519494038387095329679867683091446937124935334184444298635259362423288851019524386818096816517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4100330830597798255732729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9552139164375166248215991167364104821584974730972268853321748156554691588163771861046317464805871637782122790152673404664623392946788391638652604236637921083392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4070021451238961634607104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875 : Int) * 4100330830597798255732729 * (9552139164375166248215991167364104821584974730972268853321748156554691588163771861046317464805871637782122790152673404664623392946788391638652604236637921083392 : Int) = (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875 : Int) * 9623273779533844219113952731668675736021810883208969834542766769760519494038387095329679867683091446937124935334184444298635259362423288851019524386818096816517 * (4070021451238961634607104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))) = N3.frac (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875) (9552139164375166248215991167364104821584974730972268853321748156554691588163771861046317464805871637782122790152673404664623392946788391638652604236637921083392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9552139164375166248215991167364104821584974730972268853321748156554691588163771861046317464805871637782122790152673404664623392946788391638652604236637921083392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875 : Int) * (4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696 : Int) = (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875 : Int) * 1 * 9552139164375166248215991167364104821584974730972268853321748156554691588163771861046317464805871637782122790152673404664623392946788391638652604236637921083392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2)))) = N3.frac (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875) (4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G000082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G000082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((462707868251 : Int) * 1099511627776 - (925415736501 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G000082P02LogUp - q11EdgeS004G000082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (925415736501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (925415736501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (925415736501 : Int) = (1 : Int) * 1099511627776 * (925415736501 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082P02LogUp - q11EdgeS004G000082P02LogDown) / q11EdgeS004G000082P02LogDown) = N3.frac (1) (925415736501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-280362407722903699123450133049058014295370446814552538962211588910698668986303841227561035803757462656949302656764990554409451077882346600 : Int) * 4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696 - (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875 : Int) * 1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689) * (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) = (-190180168925568175486926961844383630240498809120215872120256448333826579383655444765513045769350641261737234367707900637401590619975047346941037923838812619702525 : Int) * 1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 * 4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) = N3.frac (-190180168925568175486926961844383630240498809120215872120256448333826579383655444765513045769350641261737234367707900637401590619975047346941037923838812619702525) (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-190180168925568175486926961844383630240498809120215872120256448333826579383655444765513045769350641261737234367707900637401590619975047346941037923838812619702525 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776) * (526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 : Int) = (638618319191072821800086625117083829719432973126316576501742843962775565690647476672695484369077998737661997817782191108403110881443782926224272298281892468384020866119563417567 : Int) * 1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) + ((q11EdgeS004G000082P02LogK : Rat) * L2.lo)) = N3.frac (638618319191072821800086625117083829719432973126316576501742843962775565690647476672695484369077998737661997817782191108403110881443782926224272298281892468384020866119563417567) (526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-280362407722903699123450133049058014295370446814552538962211588910698668986303841227561035803757462656949302656764990554409451077882346600 : Int) * 4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696 + (134974206364650853132676084997915846449771184655191416638759001858781454959301750762186132967307703405226966266264400234603611306846141815185546875 : Int) * 1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689) * (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) = (-190180168925505817403586493150236333889229771999156077832945749899339472724796687733321848360498511268306338208734685778986576467066660478517275006320196897046275 : Int) * 1626436744921061160977720765667187028917850091259962671821628001500823271436144839177245774741750348231091886575321231445743988798336524689 * 4776069582187583124107995583682052410792487365486134426660874078277345794081885930523158732402935818891061395076336702332311696473394195819326302118318960541696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) = N3.frac (-190180168925505817403586493150236333889229771999156077832945749899339472724796687733321848360498511268306338208734685778986576467066660478517275006320196897046275) (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (925415736501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-190180168925505817403586493150236333889229771999156077832945749899339472724796687733321848360498511268306338208734685778986576467066660478517275006320196897046275 : Int) * 925415736501 + (1 : Int) * 1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776) * (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) = (-190180168924313626661664589911748423135410354755931745474530022093958408530761679755867943628921261109395191441127363990705070994255325271216590938012305428938499 : Int) * 1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 * 925415736501 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) + ((q11EdgeS004G000082P02LogUp - q11EdgeS004G000082P02LogDown) / q11EdgeS004G000082P02LogDown)) = N3.frac (-190180168924313626661664589911748423135410354755931745474530022093958408530761679755867943628921261109395191441127363990705070994255325271216590938012305428938499) (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-190180168924313626661664589911748423135410354755931745474530022093958408530761679755867943628921261109395191441127363990705070994255325271216590938012305428938499 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776) * (526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 : Int) = (638618319191671037297803965624403218351456950560448787643096715977165922211305535236790617147863328295197046427015424081036563292258540097951440853349534350914497794629591951393 : Int) * 1103272073485331701668946979830554106893064581427297052558661912082066878432915649950849667185078174163835182262633778238764001885354059234264375789331679885131776 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) + ((q11EdgeS004G000082P02LogUp - q11EdgeS004G000082P02LogDown) / q11EdgeS004G000082P02LogDown)) + ((q11EdgeS004G000082P02LogK : Rat) * L2.hi)) = N3.frac (638618319191671037297803965624403218351456950560448787643096715977165922211305535236790617147863328295197046427015424081036563292258540097951440853349534350914497794629591951393) (526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1334714819899 : Int) * 526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 ≤ (638618319191072821800086625117083829719432973126316576501742843962775565690647476672695484369077998737661997817782191108403110881443782926224272298281892468384020866119563417567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459613034165653526957421193104539663091673472224152749092479630786158186477990535911408511644466689499493678362239111055400964540468360438902169131397743863070541887553763540992 rfl
  have hInt115 : (638618319191072821800086625117083829719432973126316576501742843962775565690647476672695484369077998737661997817782191108403110881443782926224272298281892468384020866119563417567 : Int) * 1099511627776 < ((1334714819899 : Int)+1) * 526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66468086079961336280411343512049934082524955656752904173789057454878647491562290946563474737578185723587520455316210751870993755999448873090655322591132424929458112446236459007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) + ((q11EdgeS004G000082P02LogK : Rat) * L2.lo))) = N3.frac (1334714819899) 1099511627776 := root129_rdn_cert (1334714819899 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1334714819902 : Int)-1) * 526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 < (638618319191671037297803965624403218351456950560448787643096715977165922211305535236790617147863328295197046427015424081036563292258540097951440853349534350914497794629591951393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65195689330446874026158756993193778807875910486460089542655248609802261039061552316576360754344081562648209702370989046422172235441805160861340270337656882744797454785700691967 rfl
  have hInt119 : (638618319191671037297803965624403218351456950560448787643096715977165922211305535236790617147863328295197046427015424081036563292258540097951440853349534350914497794629591951393 : Int) * 1099511627776 ≤ (1334714819902 : Int) * 526081120245614863237832536616589597174198427880905653266268688241036833969552826857971986382044875223081198817555321807271958296467809311992824453988876288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 460885430915167989211673779623395818366322517394445563723613439631234572930491274541395625627700793660432989115184332760849786061026004151131484183651219405255202545214299308032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) + ((q11EdgeS004G000082P02LogUp - q11EdgeS004G000082P02LogDown) / q11EdgeS004G000082P02LogDown)) + ((q11EdgeS004G000082P02LogK : Rat) * L2.hi))) = N3.frac (1334714819902) 1099511627776 := root129_rup_cert (1334714819902 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082P02LogPositive.lo = N3.frac (1334714819899) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G000082P02LogPositive.hi = N3.frac (667357409951) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1334714819899 : Int) * 1099511627776 = (1334714819899 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) + ((q11EdgeS004G000082P02LogK : Rat) * L2.lo))) = q11EdgeS004G000082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1334714819902 : Int) * 549755813888 = (667357409951 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082P02LogY * q11EdgeS004G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P02LogY) * q11EdgeS004G000082P02LogP6) / ((1 : Rat) - (q11EdgeS004G000082P02LogY ^ 2))))) + ((q11EdgeS004G000082P02LogUp - q11EdgeS004G000082P02LogDown) / q11EdgeS004G000082P02LogDown)) + ((q11EdgeS004G000082P02LogK : Rat) * L2.hi))) = q11EdgeS004G000082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082P02LogValue : QI := ⟨((1334714819899 : Rat) / 1099511627776), ((667357409951 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082P02LogValue_exact : logI q11EdgeS004G000082P02LogArgument = q11EdgeS004G000082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P02LogArgument q11EdgeS004G000082P02LogK q11EdgeS004G000082P02LogPositive q11EdgeS004G000082P02LogValue q11EdgeS004G000082P02LogK_exact q11EdgeS004G000082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P02LogArgument = N3.frac (152566019612707935015970313816351870237561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (152566019612707935015970313816351870237561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152566019612707935015970313816351870237560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P02LogPositive.lo = N3.frac (1334714819899) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082P02LogPositive.hi = N3.frac (667357409951) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G000082P02LogValue.lo = N3.frac (1334714819899) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082P02LogValue.hi = N3.frac (667357409951) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1334714819899 : Int) * 1099511627776 = (1334714819899 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082P02LogPositive.lo = q11EdgeS004G000082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (667357409951 : Int) * 549755813888 = (667357409951 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G000082P02LogPositive.hi = q11EdgeS004G000082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P02AtanMagnitude : Rat := ((372906850602193950581 : Rat) / 116217470230000000000)
def q11EdgeS004G000082P02AtanReduced : Rat := ((116217470230000000000 : Rat) / 372906850602193950581)
def q11EdgeS004G000082P02AtanRatio : Rat := ((91963030317806049419 : Rat) / 1607844872638775802324)
def q11EdgeS004G000082P02AtanDown : Rat := ((62888169673 : Rat) / 1099511627776)
def q11EdgeS004G000082P02AtanUp : Rat := ((31444084837 : Rat) / 549755813888)
def q11EdgeS004G000082P02AtanIndex : Nat := 1
theorem q11EdgeS004G000082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P02AtanArgument = q11EdgeS004G000082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P02AtanArgument = N3.frac (372906850602193950581) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (372906850602193950581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372906850602193950581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P02AtanMagnitude = N3.frac (372906850602193950581) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (372906850602193950581 : Int) * 116217470230000000000 = (372906850602193950581 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082P02AtanArgument = q11EdgeS004G000082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P02AtanMagnitude = q11EdgeS004G000082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P02AtanMagnitude = N3.frac (372906850602193950581) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (372906850602193950581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256689380372193950580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (372906850602193950581 : Int) = (116217470230000000000 : Int) * 1 * (372906850602193950581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P02AtanMagnitude) = N3.frac (116217470230000000000) (372906850602193950581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P02AtanReduced = N3.frac (116217470230000000000) (372906850602193950581) := rfl
  have hInt14 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 372906850602193950581 = (116217470230000000000 : Int) * 372906850602193950581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P02AtanMagnitude) = q11EdgeS004G000082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P02AtanIndex_exact : atIdx q11EdgeS004G000082P02AtanReduced = q11EdgeS004G000082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P02AtanReduced = N3.frac (116217470230000000000) (372906850602193950581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (372906850602193950581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372906850602193950580 rfl
  have hInt12 : (1 : Int) * 372906850602193950581 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556832911237806049419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (372906850602193950581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372906850602193950580 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (116217470230000000000 : Int) * 8 < (3 : Int) * 372906850602193950581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188980789966581851742 rfl
  have hBridge25 : q11EdgeS004G000082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G000082P02AtanIndex]
theorem q11EdgeS004G000082P02AtanRatio_exact : (q11EdgeS004G000082P02AtanReduced - (q11EdgeS004G000082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P02AtanReduced * ((q11EdgeS004G000082P02AtanIndex : Rat) / 4)) = q11EdgeS004G000082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P02AtanReduced = N3.frac (116217470230000000000) (372906850602193950581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G000082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G000082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1491627402408775802324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 4 - (1 : Int) * 372906850602193950581) * (1491627402408775802324 : Int) = (91963030317806049419 : Int) * 372906850602193950581 * 4 := rfl
  have hBridge16 : (q11EdgeS004G000082P02AtanReduced - ((q11EdgeS004G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (91963030317806049419) (1491627402408775802324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (1 : Int) * (372906850602193950581 : Int) = (29054367557500000000 : Int) * 372906850602193950581 * 4 := rfl
  have hBridge22 : (q11EdgeS004G000082P02AtanReduced * ((q11EdgeS004G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (29054367557500000000) (372906850602193950581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 372906850602193950581 + (29054367557500000000 : Int) * 1) * (372906850602193950581 : Int) = (401961218159693950581 : Int) * 1 * 372906850602193950581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P02AtanReduced * ((q11EdgeS004G000082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (401961218159693950581) (372906850602193950581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1491627402408775802324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (372906850602193950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1607844872638775802324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (401961218159693950581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91963030317806049419 : Int) * 372906850602193950581 * (1607844872638775802324 : Int) = (91963030317806049419 : Int) * 1491627402408775802324 * (401961218159693950581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P02AtanReduced - ((q11EdgeS004G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P02AtanReduced * ((q11EdgeS004G000082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91963030317806049419) (1607844872638775802324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P02AtanRatio = N3.frac (91963030317806049419) (1607844872638775802324) := rfl
  have hInt35 : (1607844872638775802324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1607844872638775802324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91963030317806049419 : Int) * 1607844872638775802324 = (91963030317806049419 : Int) * 1607844872638775802324 := rfl
  have hBridge38 : ((q11EdgeS004G000082P02AtanReduced - ((q11EdgeS004G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P02AtanReduced * ((q11EdgeS004G000082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P02AtanDown_exact : rdn q11EdgeS004G000082P02AtanRatio = q11EdgeS004G000082P02AtanDown := by
  have hBridge1 : q11EdgeS004G000082P02AtanRatio = N3.frac (91963030317806049419) (1607844872638775802324) := rfl
  have hInt2 : 0 < (1607844872638775802324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62888169673 : Int) * 1607844872638775802324 ≤ (91963030317806049419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1574160098186169342092 rfl
  have hInt4 : (91963030317806049419 : Int) * 1099511627776 < ((62888169673 : Int)+1) * 1607844872638775802324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33684774452606460231 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P02AtanRatio) = N3.frac (62888169673) 1099511627776 := root129_rdn_cert (62888169673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62888169673 : Int) * 1099511627776 = (62888169673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P02AtanRatio) = q11EdgeS004G000082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P02AtanUp_exact : rup q11EdgeS004G000082P02AtanRatio = q11EdgeS004G000082P02AtanUp := by
  have hBridge1 : q11EdgeS004G000082P02AtanRatio = N3.frac (91963030317806049419) (1607844872638775802324) := rfl
  have hInt2 : 0 < (1607844872638775802324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62888169674 : Int)-1) * 1607844872638775802324 < (91963030317806049419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1574160098186169342091 rfl
  have hInt4 : (91963030317806049419 : Int) * 1099511627776 ≤ (62888169674 : Int) * 1607844872638775802324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33684774452606460232 rfl
  have hBridge5 : (rup q11EdgeS004G000082P02AtanRatio) = N3.frac (62888169674) 1099511627776 := root129_rup_cert (62888169674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P02AtanUp = N3.frac (31444084837) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62888169674 : Int) * 549755813888 = (31444084837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P02AtanRatio) = q11EdgeS004G000082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P02AtanH0 : Rat := ((1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G000082P02AtanH1 : Rat := ((351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G000082P02AtanH2 : Rat := ((174510159243594683604982462687391851982889040477878633811840047850364033059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G000082P02AtanH3 : Rat := ((144321494551461557612854455981864006003082810090399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082P02AtanH4 : Rat := ((13262589718797540589425575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P02AtanP1 : Rat := ((3954921884820036926929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082P02AtanP2 : Rat := ((15641407115028473432671682589999158085371041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082P02AtanP3 : Rat := ((61860543308605946285439183028351676230712091375786175892369663089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082P02AtanP4 : Rat := ((244653616538063352329759469780837027082619763542023532162568348568572622455170641423681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082P02AtanP5 : Rat := ((967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082P02AtanP6 : Rat := ((3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082P02AtanH6_exact : hsum (-q11EdgeS004G000082P02AtanDown ^ 2) 6 0 = q11EdgeS004G000082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge8 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (-3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P02AtanH5_exact : hsum (-q11EdgeS004G000082P02AtanDown ^ 2) 5 1 = q11EdgeS004G000082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge8 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (-3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3954921884820036926929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH6)) = q11EdgeS004G000082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P02AtanDown ^ 2) 5 0 q11EdgeS004G000082P02AtanH6 q11EdgeS004G000082P02AtanH5 q11EdgeS004G000082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2aad492e341cd0e : q11EdgeS004G000082P02AtanH4 = N3.frac (13262589718797540589425575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanH4_exact : hsum (-q11EdgeS004G000082P02AtanDown ^ 2) 4 2 = q11EdgeS004G000082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge8 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (-3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P02AtanH4 = N3.frac (13262589718797540589425575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2aad492e341cd0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3954921884820036926929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3954921884820036926929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH5) = N3.frac (-3954921884820036926929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3954921884820036926929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262589718797540589425575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH5)) = N3.frac (13262589718797540589425575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262589718797540589425575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262589718797540589425575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH5)) = q11EdgeS004G000082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P02AtanDown ^ 2) 4 1 q11EdgeS004G000082P02AtanH5 q11EdgeS004G000082P02AtanH4 q11EdgeS004G000082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aaf9083830b07ec6 : q11EdgeS004G000082P02AtanH3 = N3.frac (144321494551461557612854455981864006003082810090399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanH3_exact : hsum (-q11EdgeS004G000082P02AtanDown ^ 2) 3 3 = q11EdgeS004G000082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge8 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (-3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P02AtanH3 = N3.frac (144321494551461557612854455981864006003082810090399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aaf9083830b07ec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P02AtanH4 = N3.frac (13262589718797540589425575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2aad492e341cd0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3954921884820036926929 : Int) * (13262589718797540589425575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-52452506328261612758620351006858991836358809175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH4) = N3.frac (-52452506328261612758620351006858991836358809175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-52452506328261612758620351006858991836358809175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144321494551461557612854455981864006003082810090399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH4)) = N3.frac (144321494551461557612854455981864006003082810090399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144321494551461557612854455981864006003082810090399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144321494551461557612854455981864006003082810090399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH4)) = q11EdgeS004G000082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P02AtanDown ^ 2) 3 2 q11EdgeS004G000082P02AtanH4 q11EdgeS004G000082P02AtanH3 q11EdgeS004G000082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aed884b347cc3b48 : q11EdgeS004G000082P02AtanH2 = N3.frac (174510159243594683604982462687391851982889040477878633811840047850364033059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanH2_exact : hsum (-q11EdgeS004G000082P02AtanDown ^ 2) 2 4 = q11EdgeS004G000082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge8 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (-3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P02AtanH2 = N3.frac (174510159243594683604982462687391851982889040477878633811840047850364033059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aed884b347cc3b48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P02AtanH3 = N3.frac (144321494551461557612854455981864006003082810090399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aaf9083830b07ec6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3954921884820036926929 : Int) * (144321494551461557612854455981864006003082810090399 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-81540033893073004752797977231416216806373062561528608439793215521064953 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH3) = N3.frac (-81540033893073004752797977231416216806373062561528608439793215521064953) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-81540033893073004752797977231416216806373062561528608439793215521064953 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174510159243594683604982462687391851982889040477878633811840047850364033059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH3)) = N3.frac (174510159243594683604982462687391851982889040477878633811840047850364033059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174510159243594683604982462687391851982889040477878633811840047850364033059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174510159243594683604982462687391851982889040477878633811840047850364033059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH3)) = q11EdgeS004G000082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P02AtanDown ^ 2) 2 3 q11EdgeS004G000082P02AtanH3 q11EdgeS004G000082P02AtanH2 q11EdgeS004G000082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_edff04206af2c880 : q11EdgeS004G000082P02AtanH1 = N3.frac (351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanH1_exact : hsum (-q11EdgeS004G000082P02AtanDown ^ 2) 1 5 = q11EdgeS004G000082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge8 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (-3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P02AtanH1 = N3.frac (351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edff04206af2c880
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P02AtanH2 = N3.frac (174510159243594683604982462687391851982889040477878633811840047850364033059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aed884b347cc3b48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3954921884820036926929 : Int) * (174510159243594683604982462687391851982889040477878633811840047850364033059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-690174047915922275719408960589251364345523880823806390603141628027102097765643397259652923345811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH2) = N3.frac (-690174047915922275719408960589251364345523880823806390603141628027102097765643397259652923345811) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-690174047915922275719408960589251364345523880823806390603141628027102097765643397259652923345811 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH2)) = N3.frac (351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH2)) = q11EdgeS004G000082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P02AtanDown ^ 2) 1 4 q11EdgeS004G000082P02AtanH2 q11EdgeS004G000082P02AtanH1 q11EdgeS004G000082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6fc9dc6864a6c3c4 : q11EdgeS004G000082P02AtanH0 = N3.frac (1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanH0_exact : hsum (-q11EdgeS004G000082P02AtanDown ^ 2) 0 6 = q11EdgeS004G000082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge8 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (-3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P02AtanH0 = N3.frac (1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fc9dc6864a6c3c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P02AtanH1 = N3.frac (351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edff04206af2c880
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3954921884820036926929 : Int) * (351747686879034241319459172557386847545100722308023900650658723662639152656040047356529091421189229 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1391134624772718273982333490802715783242131163999738137529582140877130001366445534144628842528901689230007948543754847741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH1) = N3.frac (-1391134624772718273982333490802715783242131163999738137529582140877130001366445534144628842528901689230007948543754847741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1391134624772718273982333490802715783242131163999738137529582140877130001366445534144628842528901689230007948543754847741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH1)) = N3.frac (1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P02AtanDown ^ 2)) * q11EdgeS004G000082P02AtanH1)) = q11EdgeS004G000082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P02AtanDown ^ 2) 0 5 q11EdgeS004G000082P02AtanH1 q11EdgeS004G000082P02AtanH0 q11EdgeS004G000082P02AtanH1_exact hBridge33
theorem q11EdgeS004G000082P02AtanP0_exact : (q11EdgeS004G000082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e8513eb6b28d5b8 : q11EdgeS004G000082P02AtanP1 = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanP1_exact : (q11EdgeS004G000082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P02AtanP1 = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e8513eb6b28d5b8
  have hBridge2 : q11EdgeS004G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge10 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3954921884820036926929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P02AtanP0 * (q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3954921884820036926929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3954921884820036926929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P02AtanP0 * (q11EdgeS004G000082P02AtanDown ^ 2)) = q11EdgeS004G000082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02AtanDown ^ 2) 0 q11EdgeS004G000082P02AtanP0 q11EdgeS004G000082P02AtanP1 q11EdgeS004G000082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4cbdb019d2b0863 : q11EdgeS004G000082P02AtanP2 = N3.frac (15641407115028473432671682589999158085371041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanP2_exact : (q11EdgeS004G000082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P02AtanP2 = N3.frac (15641407115028473432671682589999158085371041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4cbdb019d2b0863
  have hBridge2 : q11EdgeS004G000082P02AtanP1 = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e8513eb6b28d5b8
  have hBridge3 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge10 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3954921884820036926929 : Int) * (3954921884820036926929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15641407115028473432671682589999158085371041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P02AtanP1 * (q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (15641407115028473432671682589999158085371041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15641407115028473432671682589999158085371041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15641407115028473432671682589999158085371041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P02AtanP1 * (q11EdgeS004G000082P02AtanDown ^ 2)) = q11EdgeS004G000082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02AtanDown ^ 2) 1 q11EdgeS004G000082P02AtanP1 q11EdgeS004G000082P02AtanP2 q11EdgeS004G000082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e9c70ee6a63d4213 : q11EdgeS004G000082P02AtanP3 = N3.frac (61860543308605946285439183028351676230712091375786175892369663089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanP3_exact : (q11EdgeS004G000082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P02AtanP3 = N3.frac (61860543308605946285439183028351676230712091375786175892369663089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9c70ee6a63d4213
  have hBridge2 : q11EdgeS004G000082P02AtanP2 = N3.frac (15641407115028473432671682589999158085371041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4cbdb019d2b0863
  have hBridge3 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge10 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15641407115028473432671682589999158085371041 : Int) * (3954921884820036926929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (61860543308605946285439183028351676230712091375786175892369663089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P02AtanP2 * (q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (61860543308605946285439183028351676230712091375786175892369663089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61860543308605946285439183028351676230712091375786175892369663089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (61860543308605946285439183028351676230712091375786175892369663089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P02AtanP2 * (q11EdgeS004G000082P02AtanDown ^ 2)) = q11EdgeS004G000082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02AtanDown ^ 2) 2 q11EdgeS004G000082P02AtanP2 q11EdgeS004G000082P02AtanP3 q11EdgeS004G000082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18c52987a083aa85 : q11EdgeS004G000082P02AtanP4 = N3.frac (244653616538063352329759469780837027082619763542023532162568348568572622455170641423681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanP4_exact : (q11EdgeS004G000082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P02AtanP4 = N3.frac (244653616538063352329759469780837027082619763542023532162568348568572622455170641423681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18c52987a083aa85
  have hBridge2 : q11EdgeS004G000082P02AtanP3 = N3.frac (61860543308605946285439183028351676230712091375786175892369663089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9c70ee6a63d4213
  have hBridge3 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge10 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61860543308605946285439183028351676230712091375786175892369663089 : Int) * (3954921884820036926929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (244653616538063352329759469780837027082619763542023532162568348568572622455170641423681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P02AtanP3 * (q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (244653616538063352329759469780837027082619763542023532162568348568572622455170641423681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244653616538063352329759469780837027082619763542023532162568348568572622455170641423681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (244653616538063352329759469780837027082619763542023532162568348568572622455170641423681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P02AtanP3 * (q11EdgeS004G000082P02AtanDown ^ 2)) = q11EdgeS004G000082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02AtanDown ^ 2) 3 q11EdgeS004G000082P02AtanP3 q11EdgeS004G000082P02AtanP4 q11EdgeS004G000082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2ecf1294cc635355 : q11EdgeS004G000082P02AtanP5 = N3.frac (967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanP5_exact : (q11EdgeS004G000082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P02AtanP5 = N3.frac (967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ecf1294cc635355
  have hBridge2 : q11EdgeS004G000082P02AtanP4 = N3.frac (244653616538063352329759469780837027082619763542023532162568348568572622455170641423681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18c52987a083aa85
  have hBridge3 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge10 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244653616538063352329759469780837027082619763542023532162568348568572622455170641423681 : Int) * (3954921884820036926929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P02AtanP4 * (q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P02AtanP4 * (q11EdgeS004G000082P02AtanDown ^ 2)) = q11EdgeS004G000082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02AtanDown ^ 2) 4 q11EdgeS004G000082P02AtanP4 q11EdgeS004G000082P02AtanP5 q11EdgeS004G000082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d355f94df7420f58 : q11EdgeS004G000082P02AtanP6 = N3.frac (3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanP6_exact : (q11EdgeS004G000082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P02AtanP6 = N3.frac (3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d355f94df7420f58
  have hBridge2 : q11EdgeS004G000082P02AtanP5 = N3.frac (967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ecf1294cc635355
  have hBridge3 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62888169673 : Int) * (62888169673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3954921884820036926929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P02AtanDown ^ 2) = (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanDown) := pow_two q11EdgeS004G000082P02AtanDown
  have hBridge10 : (q11EdgeS004G000082P02AtanDown ^ 2) = N3.frac (3954921884820036926929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (967585942246756070975307554694080790479367615705462078074321016864382481395318968066933574594381156727205649 : Int) * (3954921884820036926929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P02AtanP5 * (q11EdgeS004G000082P02AtanDown ^ 2)) = N3.frac (3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P02AtanP5 * (q11EdgeS004G000082P02AtanDown ^ 2)) = q11EdgeS004G000082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P02AtanDown ^ 2) 5 q11EdgeS004G000082P02AtanP5 q11EdgeS004G000082P02AtanP6 q11EdgeS004G000082P02AtanP5_exact hBridge19
def q11EdgeS004G000082P02AtanSeries : QI := ⟨((1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961 : Rat) / (6435 * 2 ^ 520)), ((1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G000082P02AtanShifted : QI := ⟨((636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057 : Rat) / (613689422607421875 * 2 ^ 520)), ((636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G000082P02AtanPositive : QI := ⟨((2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161 : Rat) / (613689422607421875 * 2 ^ 520)), ((2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G000082P02AtanValue : QI := ⟨((348733052931 : Rat) / 274877906944), ((697466105863 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6a12e0b8b7ec68ae : q11EdgeS004G000082P02AtanSeries.lo = N3.frac (1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98cb7e1b8e3f7018 : q11EdgeS004G000082P02AtanSeries.hi = N3.frac (1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanSeries_exact : atser q11EdgeS004G000082P02AtanRatio = q11EdgeS004G000082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P02AtanRatio q11EdgeS004G000082P02AtanDown q11EdgeS004G000082P02AtanUp q11EdgeS004G000082P02AtanH0 q11EdgeS004G000082P02AtanP6 q11EdgeS004G000082P02AtanSeries
    q11EdgeS004G000082P02AtanDown_exact q11EdgeS004G000082P02AtanUp_exact q11EdgeS004G000082P02AtanH0_exact q11EdgeS004G000082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P02AtanDown = N3.frac (62888169673) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P02AtanUp = N3.frac (31444084837) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G000082P02AtanH0 = N3.frac (1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fc9dc6864a6c3c4
  have hBridge7 : q11EdgeS004G000082P02AtanP6 = N3.frac (3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d355f94df7420f58
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62888169673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62888169673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (62888169673 : Int) * (1276822555028247033605697656650688162009962236286465900713646799346743442896969945807529821031139324871542062177966254373379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (80297033482929778757154047210986974024695017831905784997608591703911387196904832609525550386013613679024206135404257727101336846335067 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanH0) = N3.frac (80297033482929778757154047210986974024695017831905784997608591703911387196904832609525550386013613679024206135404257727101336846335067) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62888169673 : Int) * (3826726818435911915729831793951812462522841433965585811270637726942091812554276435566893653517016152268408750831604751575369021921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (240655845450017093032900139485791557329012405737302385742029221094849313353457448001676460023924984976537293360015939467944821098155904401833 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanP6) = N3.frac (240655845450017093032900139485791557329012405737302385742029221094849313353457448001676460023924984976537293360015939467944821098155904401833) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (240655845450017093032900139485791557329012405737302385742029221094849313353457448001676460023924984976537293360015939467944821098155904401833 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (240655845450017093032900139485791557329012405737302385742029221094849313353457448001676460023924984976537293360015939467944821098155904401833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanP6) / (13 : Rat)) = N3.frac (240655845450017093032900139485791557329012405737302385742029221094849313353457448001676460023924984976537293360015939467944821098155904401833) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((80297033482929778757154047210986974024695017831905784997608591703911387196904832609525550386013613679024206135404257727101336846335067 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (240655845450017093032900139485791557329012405737302385742029221094849313353457448001676460023924984976537293360015939467944821098155904401833 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanH0) - ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanP6) / (13 : Rat))) = N3.frac (1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((80297033482929778757154047210986974024695017831905784997608591703911387196904832609525550386013613679024206135404257727101336846335067 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (240655845450017093032900139485791557329012405737302385742029221094849313353457448001676460023924984976537293360015939467944821098155904401833 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1261951041207664780542474902143252120041892276183060841979508458024574356989984392690960256636632791937377118412691868333962056438212950313898403068320892466631 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanH0) + ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanP6) / (13 : Rat))) = N3.frac (1261951041207664780542474902143252120041892276183060841979508458024574356989984392690960256636632791937377118412691868333962056438212950313898403068320892466631) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31444084837 : Int) * 1099511627776 - (62888169673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G000082P02AtanUp - q11EdgeS004G000082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1261951041207664780542474902143252120041892276183060841979508458024574356989984392690960256636632791937377118412691868333962056438212950313898403068320892466631 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanH0) + ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P02AtanUp - q11EdgeS004G000082P02AtanDown)) = N3.frac (1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082P02AtanSeries.lo = N3.frac (1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a12e0b8b7ec68ae
  have hBridge52 : q11EdgeS004G000082P02AtanSeries.hi = N3.frac (1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98cb7e1b8e3f7018
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanH0) - ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanP6) / (13 : Rat))) = q11EdgeS004G000082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanH0) + ((q11EdgeS004G000082P02AtanDown * q11EdgeS004G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P02AtanUp - q11EdgeS004G000082P02AtanDown)) = q11EdgeS004G000082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_daec1a181e4461a7 : q11EdgeS004G000082P02AtanShifted.lo = N3.frac (636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f42b8cde913b5a43 : q11EdgeS004G000082P02AtanShifted.hi = N3.frac (636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanShifted_exact : atanS q11EdgeS004G000082P02AtanReduced = q11EdgeS004G000082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P02AtanReduced q11EdgeS004G000082P02AtanRatio q11EdgeS004G000082P02AtanIndex q11EdgeS004G000082P02AtanSeries q11EdgeS004G000082P02AtanShifted
    q11EdgeS004G000082P02AtanIndex_exact q11EdgeS004G000082P02AtanRatio_exact q11EdgeS004G000082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P02AtanSeries.lo = N3.frac (1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a12e0b8b7ec68ae
  have hBridge9 : q11EdgeS004G000082P02AtanSeries.hi = N3.frac (1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98cb7e1b8e3f7018
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1261951041207664542293187906626330017470754185249419086257226778095212472381055508790140036713759270277681694726956741562041630022432877048525515893975534651961 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G000082P02AtanSeries.lo) = N3.frac (636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1261951041227753232463758312152192698215611301360553071027557547380353032025173659830265448402106961710590689247105354635728308056545158037394623184266869749191 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G000082P02AtanSeries.hi) = N3.frac (636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P02AtanShifted.lo = N3.frac (636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daec1a181e4461a7
  have hBridge21 : q11EdgeS004G000082P02AtanShifted.hi = N3.frac (636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f42b8cde913b5a43
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G000082P02AtanSeries.lo) = q11EdgeS004G000082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G000082P02AtanSeries.hi) = q11EdgeS004G000082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4bcaa3413761f502 : q11EdgeS004G000082P02AtanPositive.lo = N3.frac (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c51516058d0a552 : q11EdgeS004G000082P02AtanPositive.hi = N3.frac (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P02AtanPositive_exact : atanP q11EdgeS004G000082P02AtanMagnitude = q11EdgeS004G000082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P02AtanMagnitude q11EdgeS004G000082P02AtanReduced q11EdgeS004G000082P02AtanShifted q11EdgeS004G000082P02AtanPositive
    q11EdgeS004G000082P02AtanReduced_exact q11EdgeS004G000082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P02AtanMagnitude = N3.frac (372906850602193950581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (372906850602193950581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256689380372193950580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P02AtanShifted.lo = N3.frac (636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daec1a181e4461a7
  have hBridge24 : q11EdgeS004G000082P02AtanShifted.hi = N3.frac (636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f42b8cde913b5a43
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (636378664859889008212431749024547074312465160686819647511183873686327429689873566407464061611595162616725971940062543594064901878152292985264584886480240303101595998607549719 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P02AtanShifted.hi) = N3.frac (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (636378664857973201421627326792033345764342216069240878769246275892599294585353577069544408475006912635006223842852129362290993282312176454813955911272958074616115320807054057 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P02AtanShifted.lo) = N3.frac (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P02AtanPositive.lo = N3.frac (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bcaa3413761f502
  have hBridge46 : q11EdgeS004G000082P02AtanPositive.hi = N3.frac (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c51516058d0a552
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P02AtanShifted.hi) = q11EdgeS004G000082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P02AtanShifted.lo) = q11EdgeS004G000082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P02AtanValue_exact : atanI q11EdgeS004G000082P02AtanArgument = q11EdgeS004G000082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P02AtanArgument q11EdgeS004G000082P02AtanMagnitude q11EdgeS004G000082P02AtanPositive q11EdgeS004G000082P02AtanValue
    q11EdgeS004G000082P02AtanMagnitude_exact q11EdgeS004G000082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P02AtanArgument = N3.frac (372906850602193950581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (372906850602193950581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372906850602193950581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P02AtanPositive.lo = N3.frac (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bcaa3413761f502
  have hBridge10 : q11EdgeS004G000082P02AtanPositive.hi = N3.frac (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c51516058d0a552
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1394932211724 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 952736368660569032551436603483705925779165205400209218508887681264483156117823354642900680280081207416982303273392458678470852710370286248843776860083875210422456737842855936 rfl
  have hInt13 : (2672388903491610553212278054956224133820310955589169860758499315838332163765083812536622502345531601881370717488202184178824986044666577787178811110464751717396249677413309161 : Int) * 1099511627776 < ((1394932211724 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1153690487520598260802050966424854128672243951228502973523610314105378941868584721424483624131638117709613277962692447015960451876906964180973130643679580789577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P02AtanPositive.lo) = N3.frac (1394932211724) 1099511627776 := root129_rdn_cert (1394932211724 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1394932211726 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 952761367121290843682510151143131975959803196847773235382731211875587274100487552935376954545455082530303025098170757172727360807527647979058826806935952516188161206206332927 rfl
  have hInt17 : (2672388903493526360013614611469643698835201338056291429772693959415203859829766291851391465972051892243427387107471195036231872546687118846101596608608420198030814892732622103 : Int) * 1099511627776 ≤ (1394932211726 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1153665489059876449670977418765428078491605959780938956649766783494274823885920523132007349866264242596292556137914148521703943779749602450758080696827503483811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G000082P02AtanPositive.hi) = N3.frac (1394932211726) 1099511627776 := root129_rup_cert (1394932211726 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P02AtanValue.lo = N3.frac (348733052931) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G000082P02AtanValue.hi = N3.frac (697466105863) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1394932211724 : Int) * 274877906944 = (348733052931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P02AtanPositive.lo) = q11EdgeS004G000082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1394932211726 : Int) * 549755813888 = (697466105863 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P02AtanPositive.hi) = q11EdgeS004G000082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P02 : EV := ⟨⟨((1130019685 : Rat) / 274877906944), ((4520078745 : Rat) / 1099511627776)⟩, ⟨((1334714819899 : Rat) / 2199023255552), ((667357409951 : Rat) / 1099511627776)⟩, ⟨((348733052931 : Rat) / 274877906944), ((697466105863 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G000082P02AtU_exact : edge q11EdgeS004G000082P02U q11EdgeS004G000082Y = q11EdgeS004G000082P02 := by
  refine q11Edge082_exact q11EdgeS004G000082P02U q11EdgeS004G000082Y q11EdgeS004G000082P02LogArgument q11EdgeS004G000082P02AtanArgument q11EdgeS004G000082P02LogValue q11EdgeS004G000082P02AtanValue q11EdgeS004G000082P02
    q11EdgeS004G000082P02LogArgument_exact q11EdgeS004G000082P02AtanArgument_exact q11EdgeS004G000082P02LogValue_exact q11EdgeS004G000082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P02U = N3.frac (372906850602193950581) (212877805902500845000) := rfl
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
  have hInt17 : 0 < (212877805902500845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212877805902500844999 rfl
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (372906850602193950581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372906850602193950581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P02LogValue.lo = N3.frac (1334714819899) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082P02LogValue.hi = N3.frac (667357409951) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1334714819899 : Int) * (2199023255552 : Int) = (1334714819899 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.lo) = N3.frac (1334714819899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (667357409951 : Int) * (1099511627776 : Int) = (667357409951 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.hi) = N3.frac (667357409951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P02AtanValue.lo = N3.frac (348733052931) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G000082P02AtanValue.hi = N3.frac (697466105863) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1334714819899 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-864308435653 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.lo) - (1 : Rat)) = N3.frac (-864308435653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (372906850602193950581 : Int) * (-864308435653 : Int) * (468123245770484169670330941440000 : Int) = (-322306536688269234436364100464393 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.lo) - (1 : Rat))) = N3.frac (-322306536688269234436364100464393) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (348733052931 : Int) * (91430321439547689388736512 : Int) = (63326364370664854287703125 : Int) * 42575561180500169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P02AtanValue.lo) = N3.frac (63326364370664854287703125) (91430321439547689388736512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-322306536688269234436364100464393 : Int) * 91430321439547689388736512 + (63326364370664854287703125 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (1924448889534819516675899535607 : Int) * 468123245770484169670330941440000 * 91430321439547689388736512 := rfl
  have hBridge57 : ((q11EdgeS004G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P02AtanValue.lo)) = N3.frac (1924448889534819516675899535607) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((667357409951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-432154217825 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.hi) - (1 : Rat)) = N3.frac (-432154217825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (9362464915409683393406618828800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (372906850602193950581 : Int) * (-432154217825 : Int) * (9362464915409683393406618828800 : Int) = (-6446130733743010277691150372253 : Int) * 212877805902500845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.hi) - (1 : Rat))) = N3.frac (-6446130733743010277691150372253) (9362464915409683393406618828800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (697466105863 : Int) * (182860642879095378777473024 : Int) = (126652728741511298372640625 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P02AtanValue.hi) = N3.frac (126652728741511298372640625) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9362464915409683393406618828800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (96520256859893643230996070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6446130733743010277691150372253 : Int) * 182860642879095378777473024 + (126652728741511298372640625 : Int) * 9362464915409683393406618828800) * (96520256859893643230996070400 : Int) = (396793585797610298845872451 : Int) * 9362464915409683393406618828800 * 182860642879095378777473024 := rfl
  have hBridge77 : ((q11EdgeS004G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P02AtanValue.hi)) = N3.frac (396793585797610298845872451) (96520256859893643230996070400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (4520078740 : Int) * 468123245770484169670330941440000 ≤ (1924448889534819516675899535607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197184603377276177857166056620032 rfl
  have hInt80 : (1924448889534819516675899535607 : Int) * 1099511627776 < ((4520078740 : Int)+1) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270938642393207991813164884819967 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P02AtanValue.lo))) = N3.frac (4520078740) 1099511627776 := root129_rdn_cert (4520078740 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (96520256859893643230996070400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((4520078745 : Int)-1) * 96520256859893643230996070400 < (396793585797610298845872451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13580972105782212975317221375 rfl
  have hInt84 : (396793585797610298845872451 : Int) * 1099511627776 ≤ (4520078745 : Int) * 96520256859893643230996070400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82939284754111430255678849024 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P02AtanValue.hi))) = N3.frac (4520078745) 1099511627776 := root129_rup_cert (4520078745 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P02.g.lo = N3.frac (1130019685) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4520078740 : Int) * 274877906944 = (1130019685 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P02AtanValue.lo))) = q11EdgeS004G000082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P02.g.hi = N3.frac (4520078745) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4520078745 : Int) * 1099511627776 = (4520078745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P02AtanValue.hi))) = q11EdgeS004G000082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P02.l.lo = N3.frac (1334714819899) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1334714819899 : Int) * 2199023255552 = (1334714819899 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.lo) = q11EdgeS004G000082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P02.l.hi = N3.frac (667357409951) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (667357409951 : Int) * 1099511627776 = (667357409951 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P02LogValue.hi) = q11EdgeS004G000082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P02.a.lo = N3.frac (348733052931) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (348733052931 : Int) * 274877906944 = (348733052931 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G000082P02AtanValue.lo = q11EdgeS004G000082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P02.a.hi = N3.frac (697466105863) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (697466105863 : Int) * 549755813888 = (697466105863 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G000082P02AtanValue.hi = q11EdgeS004G000082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P02_exact : edge (q11EdgeS004G000082X - pinnedEdge 2) q11EdgeS004G000082Y = q11EdgeS004G000082P02 := by
  rw [q11EdgeS004G000082P02U_exact]
  exact q11EdgeS004G000082P02AtU_exact

end Li2Lean.P0.Q11Data
end
