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
def q11EdgeS004G000082P04U : Rat := ((319687399126568739331 : Rat) / 212877805902500845000)
def q11EdgeS004G000082P04LogArgument : Rat := ((115706533546970999411792425913838626327561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082P04AtanArgument : Rat := ((319687399126568739331 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082P04U_exact : q11EdgeS004G000082X - pinnedEdge 4 = q11EdgeS004G000082P04U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (24 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (319687399126568739331 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 4) = N3.frac (319687399126568739331) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P04U = N3.frac (319687399126568739331) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (319687399126568739331 : Int) * 212877805902500845000 = (319687399126568739331 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 4) = q11EdgeS004G000082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P04LogArgument_exact : q11EdgeS004G000082P04U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P04LogArgument := by
  have hBridge1 : q11EdgeS004G000082P04U = N3.frac (319687399126568739331) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319687399126568739331 : Int) * (319687399126568739331 : Int) * (45316960245862823602998225225714025000000 : Int) = (102200033160310063158892425913838626327561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082P04U * q11EdgeS004G000082P04U) = N3.frac (102200033160310063158892425913838626327561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04U ^ 2) = (q11EdgeS004G000082P04U * q11EdgeS004G000082P04U) := pow_two q11EdgeS004G000082P04U
  have hBridge8 : (q11EdgeS004G000082P04U ^ 2) = N3.frac (102200033160310063158892425913838626327561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((102200033160310063158892425913838626327561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (115706533546970999411792425913838626327561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P04U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (115706533546970999411792425913838626327561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P04LogArgument = N3.frac (115706533546970999411792425913838626327561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115706533546970999411792425913838626327561 : Int) * 45316960245862823602998225225714025000000 = (115706533546970999411792425913838626327561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082P04U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P04AtanArgument_exact : q11EdgeS004G000082P04U / q11EdgeS004G000082Y = q11EdgeS004G000082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P04U = N3.frac (319687399126568739331) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (319687399126568739331 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (319687399126568739331 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P04U / q11EdgeS004G000082Y) = N3.frac (319687399126568739331) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P04AtanArgument = N3.frac (319687399126568739331) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319687399126568739331 : Int) * 116217470230000000000 = (319687399126568739331 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P04U / q11EdgeS004G000082Y) = q11EdgeS004G000082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P04LogK : Int := 1
def q11EdgeS004G000082P04LogDown : Rat := ((701838110689 : Rat) / 549755813888)
def q11EdgeS004G000082P04LogUp : Rat := ((1403676221379 : Rat) / 1099511627776)
def q11EdgeS004G000082P04LogY : Rat := ((152082296801 : Rat) / 1251593924577)
theorem q11EdgeS004G000082P04LogK_exact : logRed q11EdgeS004G000082P04LogArgument = q11EdgeS004G000082P04LogK := by
  have hBridge1 : q11EdgeS004G000082P04LogArgument = N3.frac (115706533546970999411792425913838626327561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15420552325838781842462868809817718370041 : Int) * 115706533546970999411792425913838626327561 + (-39372867141179867149173702372823724690107 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P04LogArgument.num = (115706533546970999411792425913838626327561 : Int) ∧ q11EdgeS004G000082P04LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (15420552325838781842462868809817718370041) (-39372867141179867149173702372823724690107) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 115706533546970999411792425913838626327561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (115706533546970999411792425913838626327561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 115706533546970999411792425913838626327561 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (115706533546970999411792425913838626327561 : Int) * 1 * (90633920491725647205996450451428050000000 : Int) = (115706533546970999411792425913838626327561 : Int) * 45316960245862823602998225225714025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P04LogArgument / pow2z (1 : Int)) = N3.frac (115706533546970999411792425913838626327561) (90633920491725647205996450451428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (90633920491725647205996450451428050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90633920491725647205996450451428049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (115706533546970999411792425913838626327561 : Int) * 3 ≤ (4 : Int) * 90633920491725647205996450451428050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15416081325989590588608524064196321017317 rfl
  have hBridge42 : (q11EdgeS004G000082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (90633920491725647205996450451428050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90633920491725647205996450451428049999999 rfl
  have hInt45 : (2 : Int) * 90633920491725647205996450451428050000000 ≤ (115706533546970999411792425913838626327561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165851759657461703823384376838659778982683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G000082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 115706533546970999411792425913838626327561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G000082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G000082P04LogDown_exact : rdn (q11EdgeS004G000082P04LogArgument / pow2z q11EdgeS004G000082P04LogK) = q11EdgeS004G000082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogArgument = N3.frac (115706533546970999411792425913838626327561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (90633920491725647205996450451428050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115706533546970999411792425913838626327561 : Int) * 1 * (90633920491725647205996450451428050000000 : Int) = (115706533546970999411792425913838626327561 : Int) * 45316960245862823602998225225714025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P04LogArgument / pow2z q11EdgeS004G000082P04LogK) = N3.frac (115706533546970999411792425913838626327561) (90633920491725647205996450451428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90633920491725647205996450451428050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1403676221378 : Int) * 90633920491725647205996450451428050000000 ≤ (115706533546970999411792425913838626327561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48894332760827993411664809961551181934336 rfl
  have hInt18 : (115706533546970999411792425913838626327561 : Int) * 1099511627776 < ((1403676221378 : Int)+1) * 90633920491725647205996450451428050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41739587730897653794331640489876868065663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P04LogArgument / pow2z q11EdgeS004G000082P04LogK)) = N3.frac (1403676221378) 1099511627776 := root129_rdn_cert (1403676221378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P04LogDown = N3.frac (701838110689) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1403676221378 : Int) * 549755813888 = (701838110689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P04LogArgument / pow2z q11EdgeS004G000082P04LogK)) = q11EdgeS004G000082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P04LogUp_exact : rup (q11EdgeS004G000082P04LogArgument / pow2z q11EdgeS004G000082P04LogK) = q11EdgeS004G000082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogArgument = N3.frac (115706533546970999411792425913838626327561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (90633920491725647205996450451428050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115706533546970999411792425913838626327561 : Int) * 1 * (90633920491725647205996450451428050000000 : Int) = (115706533546970999411792425913838626327561 : Int) * 45316960245862823602998225225714025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P04LogArgument / pow2z q11EdgeS004G000082P04LogK) = N3.frac (115706533546970999411792425913838626327561) (90633920491725647205996450451428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90633920491725647205996450451428050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1403676221379 : Int)-1) * 90633920491725647205996450451428050000000 < (115706533546970999411792425913838626327561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48894332760827993411664809961551181934335 rfl
  have hInt18 : (115706533546970999411792425913838626327561 : Int) * 1099511627776 ≤ (1403676221379 : Int) * 90633920491725647205996450451428050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41739587730897653794331640489876868065664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P04LogArgument / pow2z q11EdgeS004G000082P04LogK)) = N3.frac (1403676221379) 1099511627776 := root129_rup_cert (1403676221379 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P04LogUp = N3.frac (1403676221379) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1403676221379 : Int) * 1099511627776 = (1403676221379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P04LogArgument / pow2z q11EdgeS004G000082P04LogK)) = q11EdgeS004G000082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P04LogY_exact : logCoordinate q11EdgeS004G000082P04LogDown = q11EdgeS004G000082P04LogY := by
  have hBridge1 : q11EdgeS004G000082P04LogDown = N3.frac (701838110689) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((701838110689 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (152082296801 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P04LogDown - (1 : Rat)) = N3.frac (152082296801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((701838110689 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1251593924577 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P04LogDown + (1 : Rat)) = N3.frac (1251593924577) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152082296801 : Int) * 549755813888 * (1251593924577 : Int) = (152082296801 : Int) * 549755813888 * (1251593924577 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P04LogDown - (1 : Rat)) / (q11EdgeS004G000082P04LogDown + (1 : Rat))) = N3.frac (152082296801) (1251593924577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P04LogDown = ((q11EdgeS004G000082P04LogDown - (1 : Rat)) / (q11EdgeS004G000082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P04LogDown = N3.frac (152082296801) (1251593924577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt23 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152082296801 : Int) * 1251593924577 = (152082296801 : Int) * 1251593924577 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P04LogDown = q11EdgeS004G000082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P04LogH0 : Rat := ((1216536592635537091158105366500501095008360794651766535455911658044393715034421930091100901220806195492860460834310585083396 : Rat) / 1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955)
def q11EdgeS004G000082P04LogH1 : Rat := ((259894400261197778149657083895675891900960831795888218723260653023354491573000828342452085253850841 : Rat) / 772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395)
def q11EdgeS004G000082P04LogH2 : Rat := ((99714671685563289928600232738560962788982670288504130016377401304945439776 : Rat) / 493310265400657241014982373396149577418840832129561109606039291809379499755)
def q11EdgeS004G000082P04LogH3 : Rat := ((9102144214204184251369408216153578078283350683965 : Rat) / 62982987351776903644306058919051308051150101300719)
def q11EdgeS004G000082P04LogH4 : Rat := ((645908225830408737200764 : Rat) / 5743786957472876270306073)
def q11EdgeS004G000082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P04LogP1 : Rat := ((23129025000267454833601 : Rat) / 1566487352038057164628929)
def q11EdgeS004G000082P04LogP2 : Rat := ((534951797462996939065528270138016538598627201 : Rat) / 2453882624095204038089846451391609404590263687041)
def q11EdgeS004G000082P04LogP3 : Rat := ((12372913497459668222545101698521481171586038088244106831770487380801 : Rat) / 3843976094031095384532330182307659044822136354256320334592513962151009089)
def q11EdgeS004G000082P04LogP4 : Rat := ((286173425608891298331573863313315268666138449808420751360836572639690892027654801777094401 : Rat) / 6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681)
def q11EdgeS004G000082P04LogP5 : Rat := ((6618912315320225527320684348221619618397736312788963437060312371881534573823432278527792500588586422112723768001 : Rat) / 9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649)
def q11EdgeS004G000082P04LogP6 : Rat := ((153088988415619639318951871868565891806130761537213038743625938861345549078349168216602750471334273100204516924275295507235585183401601 : Rat) / 14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921)
theorem q11EdgeS004G000082P04LogH6_exact : hsum (q11EdgeS004G000082P04LogY ^ 2) 6 0 = q11EdgeS004G000082P04LogH6 := by
  have hBridge1 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt2 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge6 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge8 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P04LogH5_exact : hsum (q11EdgeS004G000082P04LogY ^ 2) 5 1 = q11EdgeS004G000082P04LogH5 := by
  have hBridge1 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt2 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge6 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge8 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23129025000267454833601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1566487352038057164628929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH6)) = q11EdgeS004G000082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 5 0 q11EdgeS004G000082P04LogH6 q11EdgeS004G000082P04LogH5 q11EdgeS004G000082P04LogH6_exact hBridge32
theorem q11EdgeS004G000082P04LogH4_exact : hsum (q11EdgeS004G000082P04LogY ^ 2) 4 2 = q11EdgeS004G000082P04LogH4 := by
  have hBridge1 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt2 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge6 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge8 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogH4 = N3.frac (645908225830408737200764) (5743786957472876270306073) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17231360872418628810918219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23129025000267454833601 : Int) * (1 : Int) * (17231360872418628810918219 : Int) = (23129025000267454833601 : Int) * 1566487352038057164628929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH5) = N3.frac (23129025000267454833601) (17231360872418628810918219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17231360872418628810918219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5743786957472876270306073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17231360872418628810918219 + (23129025000267454833601 : Int) * 9) * (5743786957472876270306073 : Int) = (645908225830408737200764 : Int) * 9 * 17231360872418628810918219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH5)) = N3.frac (645908225830408737200764) (5743786957472876270306073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5743786957472876270306073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5743786957472876270306073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (645908225830408737200764 : Int) * 5743786957472876270306073 = (645908225830408737200764 : Int) * 5743786957472876270306073 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH5)) = q11EdgeS004G000082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 4 1 q11EdgeS004G000082P04LogH5 q11EdgeS004G000082P04LogH4 q11EdgeS004G000082P04LogH5_exact hBridge32
theorem q11EdgeS004G000082P04LogH3_exact : hsum (q11EdgeS004G000082P04LogY ^ 2) 3 3 = q11EdgeS004G000082P04LogH3 := by
  have hBridge1 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt2 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge6 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge8 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogH3 = N3.frac (9102144214204184251369408216153578078283350683965) (62982987351776903644306058919051308051150101300719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P04LogH4 = N3.frac (645908225830408737200764) (5743786957472876270306073) := rfl
  have hInt19 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5743786957472876270306073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8997569621682414806329436988435901150164300185817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23129025000267454833601 : Int) * (645908225830408737200764 : Int) * (8997569621682414806329436988435901150164300185817 : Int) = (14939227503109920719995889673953846874150071164 : Int) * 1566487352038057164628929 * 5743786957472876270306073 := rfl
  have hBridge23 : ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH4) = N3.frac (14939227503109920719995889673953846874150071164) (8997569621682414806329436988435901150164300185817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8997569621682414806329436988435901150164300185817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62982987351776903644306058919051308051150101300719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8997569621682414806329436988435901150164300185817 + (14939227503109920719995889673953846874150071164 : Int) * 7) * (62982987351776903644306058919051308051150101300719 : Int) = (9102144214204184251369408216153578078283350683965 : Int) * 7 * 8997569621682414806329436988435901150164300185817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH4)) = N3.frac (9102144214204184251369408216153578078283350683965) (62982987351776903644306058919051308051150101300719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62982987351776903644306058919051308051150101300719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62982987351776903644306058919051308051150101300719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9102144214204184251369408216153578078283350683965 : Int) * 62982987351776903644306058919051308051150101300719 = (9102144214204184251369408216153578078283350683965 : Int) * 62982987351776903644306058919051308051150101300719 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH4)) = q11EdgeS004G000082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 3 2 q11EdgeS004G000082P04LogH4 q11EdgeS004G000082P04LogH3 q11EdgeS004G000082P04LogH4_exact hBridge32
theorem q11EdgeS004G000082P04LogH2_exact : hsum (q11EdgeS004G000082P04LogY ^ 2) 2 4 = q11EdgeS004G000082P04LogH2 := by
  have hBridge1 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt2 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge6 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge8 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogH2 = N3.frac (99714671685563289928600232738560962788982670288504130016377401304945439776) (493310265400657241014982373396149577418840832129561109606039291809379499755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P04LogH3 = N3.frac (9102144214204184251369408216153578078283350683965) (62982987351776903644306058919051308051150101300719) := rfl
  have hInt19 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62982987351776903644306058919051308051150101300719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98662053080131448202996474679229915483768166425912221921207858361875899951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23129025000267454833601 : Int) * (9102144214204184251369408216153578078283350683965 : Int) * (98662053080131448202996474679229915483768166425912221921207858361875899951 : Int) = (210523721086368345120751611866209461042900772518381619033908588613907965 : Int) * 1566487352038057164628929 * 62982987351776903644306058919051308051150101300719 := rfl
  have hBridge23 : ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH3) = N3.frac (210523721086368345120751611866209461042900772518381619033908588613907965) (98662053080131448202996474679229915483768166425912221921207858361875899951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98662053080131448202996474679229915483768166425912221921207858361875899951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493310265400657241014982373396149577418840832129561109606039291809379499755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98662053080131448202996474679229915483768166425912221921207858361875899951 + (210523721086368345120751611866209461042900772518381619033908588613907965 : Int) * 5) * (493310265400657241014982373396149577418840832129561109606039291809379499755 : Int) = (99714671685563289928600232738560962788982670288504130016377401304945439776 : Int) * 5 * 98662053080131448202996474679229915483768166425912221921207858361875899951 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH3)) = N3.frac (99714671685563289928600232738560962788982670288504130016377401304945439776) (493310265400657241014982373396149577418840832129561109606039291809379499755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493310265400657241014982373396149577418840832129561109606039291809379499755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493310265400657241014982373396149577418840832129561109606039291809379499755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99714671685563289928600232738560962788982670288504130016377401304945439776 : Int) * 493310265400657241014982373396149577418840832129561109606039291809379499755 = (99714671685563289928600232738560962788982670288504130016377401304945439776 : Int) * 493310265400657241014982373396149577418840832129561109606039291809379499755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH3)) = q11EdgeS004G000082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 2 3 q11EdgeS004G000082P04LogH3 q11EdgeS004G000082P04LogH2 q11EdgeS004G000082P04LogH3_exact hBridge32
theorem q11EdgeS004G000082P04LogH1_exact : hsum (q11EdgeS004G000082P04LogY ^ 2) 1 5 = q11EdgeS004G000082P04LogH1 := by
  have hBridge1 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt2 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge6 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge8 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogH1 = N3.frac (259894400261197778149657083895675891900960831795888218723260653023354491573000828342452085253850841) (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P04LogH2 = N3.frac (99714671685563289928600232738560962788982670288504130016377401304945439776) (493310265400657241014982373396149577418840832129561109606039291809379499755) := rfl
  have hInt19 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493310265400657241014982373396149577418840832129561109606039291809379499755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23129025000267454833601 : Int) * (99714671685563289928600232738560962788982670288504130016377401304945439776 : Int) * (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 : Int) = (2306303134308854642764083673917802866788391600508490948710127842973847187485929382853673846713376 : Int) * 1566487352038057164628929 * 493310265400657241014982373396149577418840832129561109606039291809379499755 := rfl
  have hBridge23 : ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH2) = N3.frac (2306303134308854642764083673917802866788391600508490948710127842973847187485929382853673846713376) (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 + (2306303134308854642764083673917802866788391600508490948710127842973847187485929382853673846713376 : Int) * 3) * (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 : Int) = (259894400261197778149657083895675891900960831795888218723260653023354491573000828342452085253850841 : Int) * 3 * 772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH2)) = N3.frac (259894400261197778149657083895675891900960831795888218723260653023354491573000828342452085253850841) (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259894400261197778149657083895675891900960831795888218723260653023354491573000828342452085253850841 : Int) * 772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 = (259894400261197778149657083895675891900960831795888218723260653023354491573000828342452085253850841 : Int) * 772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH2)) = q11EdgeS004G000082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 1 4 q11EdgeS004G000082P04LogH2 q11EdgeS004G000082P04LogH1 q11EdgeS004G000082P04LogH2_exact hBridge32
theorem q11EdgeS004G000082P04LogH0_exact : hsum (q11EdgeS004G000082P04LogY ^ 2) 0 6 = q11EdgeS004G000082P04LogH0 := by
  have hBridge1 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt2 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge6 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge8 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P04LogH0 = N3.frac (1216536592635537091158105366500501095008360794651766535455911658044393715034421930091100901220806195492860460834310585083396) (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P04LogH1 = N3.frac (259894400261197778149657083895675891900960831795888218723260653023354491573000828342452085253850841) (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395) := rfl
  have hInt19 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23129025000267454833601 : Int) * (259894400261197778149657083895675891900960831795888218723260653023354491573000828342452085253850841 : Int) * (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 : Int) = (6011104081070759954343562777542152544723149495139692250895751558828117590076737356863775734427013134865909142524128908441 : Int) * 1566487352038057164628929 * 772764291380666770520679000665274267102517320586139183323651575541141933156544696878795234221412395 := rfl
  have hBridge23 : ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH1) = N3.frac (6011104081070759954343562777542152544723149495139692250895751558828117590076737356863775734427013134865909142524128908441) (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 + (6011104081070759954343562777542152544723149495139692250895751558828117590076737356863775734427013134865909142524128908441 : Int) * 1) * (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 : Int) = (1216536592635537091158105366500501095008360794651766535455911658044393715034421930091100901220806195492860460834310585083396 : Int) * 1 * 1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH1)) = N3.frac (1216536592635537091158105366500501095008360794651766535455911658044393715034421930091100901220806195492860460834310585083396) (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1216536592635537091158105366500501095008360794651766535455911658044393715034421930091100901220806195492860460834310585083396 : Int) * 1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 = (1216536592635537091158105366500501095008360794651766535455911658044393715034421930091100901220806195492860460834310585083396 : Int) * 1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P04LogY ^ 2) * q11EdgeS004G000082P04LogH1)) = q11EdgeS004G000082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 0 5 q11EdgeS004G000082P04LogH1 q11EdgeS004G000082P04LogH0 q11EdgeS004G000082P04LogH1_exact hBridge32
theorem q11EdgeS004G000082P04LogP0_exact : (q11EdgeS004G000082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P04LogP0 := by
  have hBridge1 : q11EdgeS004G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P04LogP1_exact : (q11EdgeS004G000082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P04LogP1 := by
  have hBridge1 : q11EdgeS004G000082P04LogP1 = N3.frac (23129025000267454833601) (1566487352038057164628929) := rfl
  have hBridge2 : q11EdgeS004G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt4 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge8 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge10 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23129025000267454833601 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1 * 1566487352038057164628929 := rfl
  have hBridge15 : (q11EdgeS004G000082P04LogP0 * (q11EdgeS004G000082P04LogY ^ 2)) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23129025000267454833601 : Int) * 1566487352038057164628929 = (23129025000267454833601 : Int) * 1566487352038057164628929 := rfl
  have hBridge19 : (q11EdgeS004G000082P04LogP0 * (q11EdgeS004G000082P04LogY ^ 2)) = q11EdgeS004G000082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 0 q11EdgeS004G000082P04LogP0 q11EdgeS004G000082P04LogP1 q11EdgeS004G000082P04LogP0_exact hBridge19
theorem q11EdgeS004G000082P04LogP2_exact : (q11EdgeS004G000082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P04LogP2 := by
  have hBridge1 : q11EdgeS004G000082P04LogP2 = N3.frac (534951797462996939065528270138016538598627201) (2453882624095204038089846451391609404590263687041) := rfl
  have hBridge2 : q11EdgeS004G000082P04LogP1 = N3.frac (23129025000267454833601) (1566487352038057164628929) := rfl
  have hBridge3 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt4 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge8 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge10 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge9.trans hBridge8
  have hInt11 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2453882624095204038089846451391609404590263687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23129025000267454833601 : Int) * (23129025000267454833601 : Int) * (2453882624095204038089846451391609404590263687041 : Int) = (534951797462996939065528270138016538598627201 : Int) * 1566487352038057164628929 * 1566487352038057164628929 := rfl
  have hBridge15 : (q11EdgeS004G000082P04LogP1 * (q11EdgeS004G000082P04LogY ^ 2)) = N3.frac (534951797462996939065528270138016538598627201) (2453882624095204038089846451391609404590263687041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2453882624095204038089846451391609404590263687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2453882624095204038089846451391609404590263687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (534951797462996939065528270138016538598627201 : Int) * 2453882624095204038089846451391609404590263687041 = (534951797462996939065528270138016538598627201 : Int) * 2453882624095204038089846451391609404590263687041 := rfl
  have hBridge19 : (q11EdgeS004G000082P04LogP1 * (q11EdgeS004G000082P04LogY ^ 2)) = q11EdgeS004G000082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 1 q11EdgeS004G000082P04LogP1 q11EdgeS004G000082P04LogP2 q11EdgeS004G000082P04LogP1_exact hBridge19
theorem q11EdgeS004G000082P04LogP3_exact : (q11EdgeS004G000082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P04LogP3 := by
  have hBridge1 : q11EdgeS004G000082P04LogP3 = N3.frac (12372913497459668222545101698521481171586038088244106831770487380801) (3843976094031095384532330182307659044822136354256320334592513962151009089) := rfl
  have hBridge2 : q11EdgeS004G000082P04LogP2 = N3.frac (534951797462996939065528270138016538598627201) (2453882624095204038089846451391609404590263687041) := rfl
  have hBridge3 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt4 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge8 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge10 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge9.trans hBridge8
  have hInt11 : (2453882624095204038089846451391609404590263687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3843976094031095384532330182307659044822136354256320334592513962151009089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (534951797462996939065528270138016538598627201 : Int) * (23129025000267454833601 : Int) * (3843976094031095384532330182307659044822136354256320334592513962151009089 : Int) = (12372913497459668222545101698521481171586038088244106831770487380801 : Int) * 2453882624095204038089846451391609404590263687041 * 1566487352038057164628929 := rfl
  have hBridge15 : (q11EdgeS004G000082P04LogP2 * (q11EdgeS004G000082P04LogY ^ 2)) = N3.frac (12372913497459668222545101698521481171586038088244106831770487380801) (3843976094031095384532330182307659044822136354256320334592513962151009089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3843976094031095384532330182307659044822136354256320334592513962151009089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3843976094031095384532330182307659044822136354256320334592513962151009089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12372913497459668222545101698521481171586038088244106831770487380801 : Int) * 3843976094031095384532330182307659044822136354256320334592513962151009089 = (12372913497459668222545101698521481171586038088244106831770487380801 : Int) * 3843976094031095384532330182307659044822136354256320334592513962151009089 := rfl
  have hBridge19 : (q11EdgeS004G000082P04LogP2 * (q11EdgeS004G000082P04LogY ^ 2)) = q11EdgeS004G000082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 2 q11EdgeS004G000082P04LogP2 q11EdgeS004G000082P04LogP3 q11EdgeS004G000082P04LogP2_exact hBridge19
theorem q11EdgeS004G000082P04LogP4_exact : (q11EdgeS004G000082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P04LogP4 := by
  have hBridge1 : q11EdgeS004G000082P04LogP4 = N3.frac (286173425608891298331573863313315268666138449808420751360836572639690892027654801777094401) (6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681) := rfl
  have hBridge2 : q11EdgeS004G000082P04LogP3 = N3.frac (12372913497459668222545101698521481171586038088244106831770487380801) (3843976094031095384532330182307659044822136354256320334592513962151009089) := rfl
  have hBridge3 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt4 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge8 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge10 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge9.trans hBridge8
  have hInt11 : (3843976094031095384532330182307659044822136354256320334592513962151009089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12372913497459668222545101698521481171586038088244106831770487380801 : Int) * (23129025000267454833601 : Int) * (6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681 : Int) = (286173425608891298331573863313315268666138449808420751360836572639690892027654801777094401 : Int) * 3843976094031095384532330182307659044822136354256320334592513962151009089 * 1566487352038057164628929 := rfl
  have hBridge15 : (q11EdgeS004G000082P04LogP3 * (q11EdgeS004G000082P04LogY ^ 2)) = N3.frac (286173425608891298331573863313315268666138449808420751360836572639690892027654801777094401) (6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286173425608891298331573863313315268666138449808420751360836572639690892027654801777094401 : Int) * 6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681 = (286173425608891298331573863313315268666138449808420751360836572639690892027654801777094401 : Int) * 6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681 := rfl
  have hBridge19 : (q11EdgeS004G000082P04LogP3 * (q11EdgeS004G000082P04LogY ^ 2)) = q11EdgeS004G000082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 3 q11EdgeS004G000082P04LogP3 q11EdgeS004G000082P04LogP4 q11EdgeS004G000082P04LogP3_exact hBridge19
theorem q11EdgeS004G000082P04LogP5_exact : (q11EdgeS004G000082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P04LogP5 := by
  have hBridge1 : q11EdgeS004G000082P04LogP5 = N3.frac (6618912315320225527320684348221619618397736312788963437060312371881534573823432278527792500588586422112723768001) (9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649) := rfl
  have hBridge2 : q11EdgeS004G000082P04LogP4 = N3.frac (286173425608891298331573863313315268666138449808420751360836572639690892027654801777094401) (6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681) := rfl
  have hBridge3 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt4 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge8 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge10 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge9.trans hBridge8
  have hInt11 : (6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (286173425608891298331573863313315268666138449808420751360836572639690892027654801777094401 : Int) * (23129025000267454833601 : Int) * (9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649 : Int) = (6618912315320225527320684348221619618397736312788963437060312371881534573823432278527792500588586422112723768001 : Int) * 6021539932836364445615680524664474808591044056515370259664817471749157920700348287367235591335681 * 1566487352038057164628929 := rfl
  have hBridge15 : (q11EdgeS004G000082P04LogP4 * (q11EdgeS004G000082P04LogY ^ 2)) = N3.frac (6618912315320225527320684348221619618397736312788963437060312371881534573823432278527792500588586422112723768001) (9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6618912315320225527320684348221619618397736312788963437060312371881534573823432278527792500588586422112723768001 : Int) * 9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649 = (6618912315320225527320684348221619618397736312788963437060312371881534573823432278527792500588586422112723768001 : Int) * 9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649 := rfl
  have hBridge19 : (q11EdgeS004G000082P04LogP4 * (q11EdgeS004G000082P04LogY ^ 2)) = q11EdgeS004G000082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 4 q11EdgeS004G000082P04LogP4 q11EdgeS004G000082P04LogP5 q11EdgeS004G000082P04LogP4_exact hBridge19
theorem q11EdgeS004G000082P04LogP6_exact : (q11EdgeS004G000082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P04LogP6 := by
  have hBridge1 : q11EdgeS004G000082P04LogP6 = N3.frac (153088988415619639318951871868565891806130761537213038743625938861345549078349168216602750471334273100204516924275295507235585183401601) (14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921) := rfl
  have hBridge2 : q11EdgeS004G000082P04LogP5 = N3.frac (6618912315320225527320684348221619618397736312788963437060312371881534573823432278527792500588586422112723768001) (9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649) := rfl
  have hBridge3 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hInt4 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge8 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge10 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge9.trans hBridge8
  have hInt11 : (9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6618912315320225527320684348221619618397736312788963437060312371881534573823432278527792500588586422112723768001 : Int) * (23129025000267454833601 : Int) * (14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921 : Int) = (153088988415619639318951871868565891806130761537213038743625938861345549078349168216602750471334273100204516924275295507235585183401601 : Int) * 9432666144580257126263078990049030720495877754467222154844279790796615045020871631695354224569188433958399104091842515649 * 1566487352038057164628929 := rfl
  have hBridge15 : (q11EdgeS004G000082P04LogP5 * (q11EdgeS004G000082P04LogY ^ 2)) = N3.frac (153088988415619639318951871868565891806130761537213038743625938861345549078349168216602750471334273100204516924275295507235585183401601) (14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153088988415619639318951871868565891806130761537213038743625938861345549078349168216602750471334273100204516924275295507235585183401601 : Int) * 14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921 = (153088988415619639318951871868565891806130761537213038743625938861345549078349168216602750471334273100204516924275295507235585183401601 : Int) * 14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921 := rfl
  have hBridge19 : (q11EdgeS004G000082P04LogP5 * (q11EdgeS004G000082P04LogY ^ 2)) = q11EdgeS004G000082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04LogY ^ 2) 5 q11EdgeS004G000082P04LogP5 q11EdgeS004G000082P04LogP6 q11EdgeS004G000082P04LogP5_exact hBridge19
def q11EdgeS004G000082P04LogPositive : QI := ⟨((1030655527421 : Rat) / 1099511627776), ((257663881857 : Rat) / 274877906944)⟩
theorem q11EdgeS004G000082P04LogPositive_exact : logPos q11EdgeS004G000082P04LogArgument q11EdgeS004G000082P04LogK = q11EdgeS004G000082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P04LogArgument q11EdgeS004G000082P04LogK q11EdgeS004G000082P04LogDown q11EdgeS004G000082P04LogUp q11EdgeS004G000082P04LogY q11EdgeS004G000082P04LogH0 q11EdgeS004G000082P04LogP6 q11EdgeS004G000082P04LogPositive
    q11EdgeS004G000082P04LogDown_exact q11EdgeS004G000082P04LogUp_exact q11EdgeS004G000082P04LogY_exact q11EdgeS004G000082P04LogH0_exact q11EdgeS004G000082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P04LogDown = N3.frac (701838110689) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082P04LogUp = N3.frac (1403676221379) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082P04LogY = N3.frac (152082296801) (1251593924577) := rfl
  have hBridge7 : q11EdgeS004G000082P04LogH0 = N3.frac (1216536592635537091158105366500501095008360794651766535455911658044393715034421930091100901220806195492860460834310585083396) (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955) := rfl
  have hBridge8 : q11EdgeS004G000082P04LogP6 = N3.frac (153088988415619639318951871868565891806130761537213038743625938861345549078349168216602750471334273100204516924275295507235585183401601) (14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (701838110689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701838110688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1251593924577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251593924576 rfl
  have hInt15 : (0 : Int) * 1251593924577 ≤ (152082296801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152082296801 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G000082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152082296801 : Int) * (1216536592635537091158105366500501095008360794651766535455911658044393715034421930091100901220806195492860460834310585083396 : Int) * (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 : Int) = (185013679150474982717551173164960090246287025948722171684165446628743504203963971903578080228301231059444833081081258484868993809016196 : Int) * 1251593924577 * 1210525488554466331203761803722958942463637645156626843205015906485565597444345192734237125486379182357994551691786456174955 := rfl
  have hBridge21 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0) = N3.frac (185013679150474982717551173164960090246287025948722171684165446628743504203963971903578080228301231059444833081081258484868993809016196) (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (185013679150474982717551173164960090246287025948722171684165446628743504203963971903578080228301231059444833081081258484868993809016196 : Int) * (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 : Int) = (370027358300949965435102346329920180492574051897444343368330893257487008407927943807156160456602462118889666162162516969737987618032392 : Int) * 1 * 1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) = N3.frac (370027358300949965435102346329920180492574051897444343368330893257487008407927943807156160456602462118889666162162516969737987618032392) (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18493742336516570780617265220724620656527386329157486085226799748712838925578941430648830527016093061793758344866615590369797433178980667998689134471991928417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152082296801 : Int) * (153088988415619639318951871868565891806130761537213038743625938861345549078349168216602750471334273100204516924275295507235585183401601 : Int) * (18493742336516570780617265220724620656527386329157486085226799748712838925578941430648830527016093061793758344866615590369797433178980667998689134471991928417 : Int) = (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401 : Int) * 1251593924577 * 14776152211482556665552996104749819721949002006814561627174212528242761185522396501025525708707710798913569361410135823602918883265604980960609921 := rfl
  have hBridge31 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) = N3.frac (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401) (18493742336516570780617265220724620656527386329157486085226799748712838925578941430648830527016093061793758344866615590369797433178980667998689134471991928417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1251593924577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (152082296801 : Int) * (152082296801 : Int) * (1566487352038057164628929 : Int) = (23129025000267454833601 : Int) * 1251593924577 * 1251593924577 := rfl
  have hBridge36 : (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) = N3.frac (23129025000267454833601) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G000082P04LogY ^ 2) = (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogY) := pow_two q11EdgeS004G000082P04LogY
  have hBridge38 : (q11EdgeS004G000082P04LogY ^ 2) = N3.frac (23129025000267454833601) (1566487352038057164628929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1566487352038057164628929 - (23129025000267454833601 : Int) * 1) * (1566487352038057164628929 : Int) = (1543358327037789709795328 : Int) * 1 * 1566487352038057164628929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2)) = N3.frac (1543358327037789709795328) (1566487352038057164628929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18493742336516570780617265220724620656527386329157486085226799748712838925578941430648830527016093061793758344866615590369797433178980667998689134471991928417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1566487352038057164628929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18220684128741520326132737946167007438474921931348647867247088628930504194281420858809374062980144683686758463953148328367034777984239777777158560515719430144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1543358327037789709795328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401 : Int) * 1566487352038057164628929 * (18220684128741520326132737946167007438474921931348647867247088628930504194281420858809374062980144683686758463953148328367034777984239777777158560515719430144 : Int) = (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401 : Int) * 18493742336516570780617265220724620656527386329157486085226799748712838925578941430648830527016093061793758344866615590369797433178980667998689134471991928417 * (1543358327037789709795328 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))) = N3.frac (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401) (18220684128741520326132737946167007438474921931348647867247088628930504194281420858809374062980144683686758463953148328367034777984239777777158560515719430144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18220684128741520326132737946167007438474921931348647867247088628930504194281420858809374062980144683686758463953148328367034777984239777777158560515719430144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401 : Int) * (9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072 : Int) = (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401 : Int) * 1 * 18220684128741520326132737946167007438474921931348647867247088628930504194281420858809374062980144683686758463953148328367034777984239777777158560515719430144 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2)))) = N3.frac (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401) (9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G000082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G000082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G000082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1403676221379 : Int) * 549755813888 - (701838110689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G000082P04LogUp - q11EdgeS004G000082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1403676221378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (701838110689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1403676221378 : Int) = (1 : Int) * 1099511627776 * (701838110689 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G000082P04LogUp - q11EdgeS004G000082P04LogDown) / q11EdgeS004G000082P04LogDown) = N3.frac (1) (1403676221378) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((370027358300949965435102346329920180492574051897444343368330893257487008407927943807156160456602462118889666162162516969737987618032392 : Int) * 9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072 - (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401 : Int) * 1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035) * (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) = (856627206989386773362050395176952742845253000002307412639676294470688508382958588517959763285346137419099614229931185561666010096123404423727473077499268712479 : Int) * 1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 * 9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) = N3.frac (856627206989386773362050395176952742845253000002307412639676294470688508382958588517959763285346137419099614229931185561666010096123404423727473077499268712479) (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G000082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((856627206989386773362050395176952742845253000002307412639676294470688508382958588517959763285346137419099614229931185561666010096123404423727473077499268712479 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720) * (334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 : Int) = (313551736316076611098639240798420062831885834555387064361260995707870580925119847082918362717227251172023611194408358192999729908124477570022863162862853220110210909360469999 : Int) * 3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) + ((q11EdgeS004G000082P04LogK : Rat) * L2.lo)) = N3.frac (313551736316076611098639240798420062831885834555387064361260995707870580925119847082918362717227251172023611194408358192999729908124477570022863162862853220110210909360469999) (334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((370027358300949965435102346329920180492574051897444343368330893257487008407927943807156160456602462118889666162162516969737987618032392 : Int) * 9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072 + (23282124973189116731229408081749760419885232427518588364575232180833433781153810203828855353094401564108893756678463133163384108891000302060578401 : Int) * 1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035) * (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) = (856627207007314009591406015059999387068200315525619041608865607511411437162200332529448197142294356040982303434295033754308426708659210187573543310085914081249 : Int) * 1515086347020374810093126952587506552437101777417221106546072283409980273506943721110167309241632550804994761943106705580226744186369035 * 9110342064370760163066368973083503719237460965674323933623544314465252097140710429404687031490072341843379231976574164183517388992119888888579280257859715072 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) = N3.frac (856627207007314009591406015059999387068200315525619041608865607511411437162200332529448197142294356040982303434295033754308426708659210187573543310085914081249) (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1403676221378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((856627207007314009591406015059999387068200315525619041608865607511411437162200332529448197142294356040982303434295033754308426708659210187573543310085914081249 : Int) * 1403676221378 + (1 : Int) * 3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720) * (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) = (856627207009812792174856363932324068402884277082445817121581294935340900960407529445179701210549349988994257495359933969091255014491674022662828353661752555489 : Int) * 3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 * 1403676221378 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) + ((q11EdgeS004G000082P04LogUp - q11EdgeS004G000082P04LogDown) / q11EdgeS004G000082P04LogDown)) = N3.frac (856627207009812792174856363932324068402884277082445817121581294935340900960407529445179701210549349988994257495359933969091255014491674022662828353661752555489) (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G000082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((856627207009812792174856363932324068402884277082445817121581294935340900960407529445179701210549349988994257495359933969091255014491674022662828353661752555489 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720) * (334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 : Int) = (313551736318024588051794133762797854066895202415682889691405059937495997422531003307005988219108124478795409115832501627432231312188584573439497672037624529031271759780399121 : Int) * 3507481694782742662780552054637148931906422471784614714445064561069122057399173515320804507123677851609701004310981053210654194761966157222103022899275990302720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) + ((q11EdgeS004G000082P04LogUp - q11EdgeS004G000082P04LogDown) / q11EdgeS004G000082P04LogDown)) + ((q11EdgeS004G000082P04LogK : Rat) * L2.hi)) = N3.frac (313551736318024588051794133762797854066895202415682889691405059937495997422531003307005988219108124478795409115832501627432231312188584573439497672037624529031271759780399121) (334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1030655527421 : Int) * 334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 ≤ (313551736316076611098639240798420062831885834555387064361260995707870580925119847082918362717227251172023611194408358192999729908124477570022863162862853220110210909360469999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37508524251875933561598337168969604215701732384909413619151896473069588293718111663612382933110023955104600995964721614204817330552889401499564224843103069603563748903092224 rfl
  have hInt114 : (313551736316076611098639240798420062831885834555387064361260995707870580925119847082918362717227251172023611194408358192999729908124477570022863162862853220110210909360469999 : Int) * 1099511627776 < ((1030655527421 : Int)+1) * 334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296990996506060798042076747387338086586531245652411173009291302786604680180781926037117417016886719400617922150758172406891812266344823041099066956804768930396436251096907775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) + ((q11EdgeS004G000082P04LogK : Rat) * L2.lo))) = N3.frac (1030655527421) 1099511627776 := root129_rdn_cert (1030655527421 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1030655527428 : Int)-1) * 334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 < (313551736318024588051794133762797854066895202415682889691405059937495997422531003307005988219108124478795409115832501627432231312188584573439497672037624529031271759780399121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172334710337724805861623053659778874084944933805058555548229836725528847335536821490961542402216900175962753815010103069556832931632017444315385479293637003566685829669584895 rfl
  have hInt118 : (313551736318024588051794133762797854066895202415682889691405059937495997422531003307005988219108124478795409115832501627432231312188584573439497672037624529031271759780399121 : Int) * 1099511627776 ≤ (1030655527428 : Int) * 334499520757936731603675084556307690802232978037320586628443199259674268474500037700729799949996743355722523146722894021096629596897712442598631181647872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162164810420211925742052030896528816717288044232262031080213362534145421138963216209768257547779843179759769331712790951539796665265694998283245702354234996433314170330415104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) + ((q11EdgeS004G000082P04LogUp - q11EdgeS004G000082P04LogDown) / q11EdgeS004G000082P04LogDown)) + ((q11EdgeS004G000082P04LogK : Rat) * L2.hi))) = N3.frac (1030655527428) 1099511627776 := root129_rup_cert (1030655527428 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G000082P04LogPositive.lo = N3.frac (1030655527421) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G000082P04LogPositive.hi = N3.frac (257663881857) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1030655527421 : Int) * 1099511627776 = (1030655527421 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) + ((q11EdgeS004G000082P04LogK : Rat) * L2.lo))) = q11EdgeS004G000082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1030655527428 : Int) * 274877906944 = (257663881857 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P04LogY * q11EdgeS004G000082P04LogP6) / ((1 : Rat) - (q11EdgeS004G000082P04LogY ^ 2))))) + ((q11EdgeS004G000082P04LogUp - q11EdgeS004G000082P04LogDown) / q11EdgeS004G000082P04LogDown)) + ((q11EdgeS004G000082P04LogK : Rat) * L2.hi))) = q11EdgeS004G000082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G000082P04LogValue : QI := ⟨((1030655527421 : Rat) / 1099511627776), ((257663881857 : Rat) / 274877906944)⟩
theorem q11EdgeS004G000082P04LogValue_exact : logI q11EdgeS004G000082P04LogArgument = q11EdgeS004G000082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P04LogArgument q11EdgeS004G000082P04LogK q11EdgeS004G000082P04LogPositive q11EdgeS004G000082P04LogValue q11EdgeS004G000082P04LogK_exact q11EdgeS004G000082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P04LogArgument = N3.frac (115706533546970999411792425913838626327561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (115706533546970999411792425913838626327561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115706533546970999411792425913838626327560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P04LogPositive.lo = N3.frac (1030655527421) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082P04LogPositive.hi = N3.frac (257663881857) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G000082P04LogValue.lo = N3.frac (1030655527421) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082P04LogValue.hi = N3.frac (257663881857) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1030655527421 : Int) * 1099511627776 = (1030655527421 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082P04LogPositive.lo = q11EdgeS004G000082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (257663881857 : Int) * 274877906944 = (257663881857 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G000082P04LogPositive.hi = q11EdgeS004G000082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P04AtanMagnitude : Rat := ((319687399126568739331 : Rat) / 116217470230000000000)
def q11EdgeS004G000082P04AtanReduced : Rat := ((116217470230000000000 : Rat) / 319687399126568739331)
def q11EdgeS004G000082P04AtanRatio : Rat := ((145182481793431260669 : Rat) / 1394967066736274957324)
def q11EdgeS004G000082P04AtanDown : Rat := ((57216342481 : Rat) / 549755813888)
def q11EdgeS004G000082P04AtanUp : Rat := ((114432684963 : Rat) / 1099511627776)
def q11EdgeS004G000082P04AtanIndex : Nat := 1
theorem q11EdgeS004G000082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P04AtanArgument = q11EdgeS004G000082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P04AtanArgument = N3.frac (319687399126568739331) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (319687399126568739331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319687399126568739331 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P04AtanMagnitude = N3.frac (319687399126568739331) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (319687399126568739331 : Int) * 116217470230000000000 = (319687399126568739331 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082P04AtanArgument = q11EdgeS004G000082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P04AtanMagnitude = q11EdgeS004G000082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P04AtanMagnitude = N3.frac (319687399126568739331) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (319687399126568739331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203469928896568739330 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (319687399126568739331 : Int) = (116217470230000000000 : Int) * 1 * (319687399126568739331 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P04AtanMagnitude) = N3.frac (116217470230000000000) (319687399126568739331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P04AtanReduced = N3.frac (116217470230000000000) (319687399126568739331) := rfl
  have hInt14 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 319687399126568739331 = (116217470230000000000 : Int) * 319687399126568739331 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P04AtanMagnitude) = q11EdgeS004G000082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P04AtanIndex_exact : atIdx q11EdgeS004G000082P04AtanReduced = q11EdgeS004G000082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P04AtanReduced = N3.frac (116217470230000000000) (319687399126568739331) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (319687399126568739331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319687399126568739330 rfl
  have hInt12 : (1 : Int) * 319687399126568739331 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610052362713431260669 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (319687399126568739331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319687399126568739330 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (116217470230000000000 : Int) * 8 < (3 : Int) * 319687399126568739331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29322435539706217992 rfl
  have hBridge25 : q11EdgeS004G000082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G000082P04AtanIndex]
theorem q11EdgeS004G000082P04AtanRatio_exact : (q11EdgeS004G000082P04AtanReduced - (q11EdgeS004G000082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P04AtanReduced * ((q11EdgeS004G000082P04AtanIndex : Rat) / 4)) = q11EdgeS004G000082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P04AtanReduced = N3.frac (116217470230000000000) (319687399126568739331) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G000082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G000082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1278749596506274957324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 4 - (1 : Int) * 319687399126568739331) * (1278749596506274957324 : Int) = (145182481793431260669 : Int) * 319687399126568739331 * 4 := rfl
  have hBridge16 : (q11EdgeS004G000082P04AtanReduced - ((q11EdgeS004G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (145182481793431260669) (1278749596506274957324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (1 : Int) * (319687399126568739331 : Int) = (29054367557500000000 : Int) * 319687399126568739331 * 4 := rfl
  have hBridge22 : (q11EdgeS004G000082P04AtanReduced * ((q11EdgeS004G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (29054367557500000000) (319687399126568739331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 319687399126568739331 + (29054367557500000000 : Int) * 1) * (319687399126568739331 : Int) = (348741766684068739331 : Int) * 1 * 319687399126568739331 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P04AtanReduced * ((q11EdgeS004G000082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (348741766684068739331) (319687399126568739331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1278749596506274957324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (319687399126568739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1394967066736274957324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348741766684068739331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (145182481793431260669 : Int) * 319687399126568739331 * (1394967066736274957324 : Int) = (145182481793431260669 : Int) * 1278749596506274957324 * (348741766684068739331 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P04AtanReduced - ((q11EdgeS004G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P04AtanReduced * ((q11EdgeS004G000082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (145182481793431260669) (1394967066736274957324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P04AtanRatio = N3.frac (145182481793431260669) (1394967066736274957324) := rfl
  have hInt35 : (1394967066736274957324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1394967066736274957324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (145182481793431260669 : Int) * 1394967066736274957324 = (145182481793431260669 : Int) * 1394967066736274957324 := rfl
  have hBridge38 : ((q11EdgeS004G000082P04AtanReduced - ((q11EdgeS004G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P04AtanReduced * ((q11EdgeS004G000082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P04AtanDown_exact : rdn q11EdgeS004G000082P04AtanRatio = q11EdgeS004G000082P04AtanDown := by
  have hBridge1 : q11EdgeS004G000082P04AtanRatio = N3.frac (145182481793431260669) (1394967066736274957324) := rfl
  have hInt2 : 0 < (1394967066736274957324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114432684962 : Int) * 1394967066736274957324 ≤ (145182481793431260669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057707473668670180456 rfl
  have hInt4 : (145182481793431260669 : Int) * 1099511627776 < ((114432684962 : Int)+1) * 1394967066736274957324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337259593067604776867 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P04AtanRatio) = N3.frac (114432684962) 1099511627776 := root129_rdn_cert (114432684962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114432684962 : Int) * 549755813888 = (57216342481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P04AtanRatio) = q11EdgeS004G000082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P04AtanUp_exact : rup q11EdgeS004G000082P04AtanRatio = q11EdgeS004G000082P04AtanUp := by
  have hBridge1 : q11EdgeS004G000082P04AtanRatio = N3.frac (145182481793431260669) (1394967066736274957324) := rfl
  have hInt2 : 0 < (1394967066736274957324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114432684963 : Int)-1) * 1394967066736274957324 < (145182481793431260669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057707473668670180455 rfl
  have hInt4 : (145182481793431260669 : Int) * 1099511627776 ≤ (114432684963 : Int) * 1394967066736274957324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337259593067604776868 rfl
  have hBridge5 : (rup q11EdgeS004G000082P04AtanRatio) = N3.frac (114432684963) 1099511627776 := root129_rup_cert (114432684963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P04AtanUp = N3.frac (114432684963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114432684963 : Int) * 1099511627776 = (114432684963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P04AtanRatio) = q11EdgeS004G000082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P04AtanH0 : Rat := ((8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G000082P04AtanH1 : Rat := ((9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G000082P04AtanH2 : Rat := ((18984855394558981452701634640090557214021775398415760865434933574628167717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G000082P04AtanH3 : Rat := ((8967531370156079505977442130438215110471394456319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G000082P04AtanH4 : Rat := ((3295082615318102463323735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G000082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P04AtanP1 : Rat := ((3273709846903085235361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G000082P04AtanP2 : Rat := ((10717176161710221770372629071139032764800321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G000082P04AtanP3 : Rat := ((35084925131585764764915801102870157818425357298414154446453350881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G000082P04AtanP4 : Rat := ((114857864881129841574425927699324861584086332249962255695367880339151603378075001703041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G000082P04AtanP5 : Rat := ((376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G000082P04AtanP6 : Rat := ((1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G000082P04AtanH6_exact : hsum (-q11EdgeS004G000082P04AtanDown ^ 2) 6 0 = q11EdgeS004G000082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge8 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (-3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P04AtanH5_exact : hsum (-q11EdgeS004G000082P04AtanDown ^ 2) 5 1 = q11EdgeS004G000082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge8 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (-3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3273709846903085235361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH6)) = q11EdgeS004G000082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P04AtanDown ^ 2) 5 0 q11EdgeS004G000082P04AtanH6 q11EdgeS004G000082P04AtanH5 q11EdgeS004G000082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_749dc66fb24c9cfe : q11EdgeS004G000082P04AtanH4 = N3.frac (3295082615318102463323735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanH4_exact : hsum (-q11EdgeS004G000082P04AtanDown ^ 2) 4 2 = q11EdgeS004G000082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge8 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (-3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P04AtanH4 = N3.frac (3295082615318102463323735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_749dc66fb24c9cfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3273709846903085235361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3273709846903085235361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH5) = N3.frac (-3273709846903085235361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3273709846903085235361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295082615318102463323735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH5)) = N3.frac (3295082615318102463323735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295082615318102463323735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295082615318102463323735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH5)) = q11EdgeS004G000082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P04AtanDown ^ 2) 4 1 q11EdgeS004G000082P04AtanH5 q11EdgeS004G000082P04AtanH4 q11EdgeS004G000082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ea485d45cc02ddf : q11EdgeS004G000082P04AtanH3 = N3.frac (8967531370156079505977442130438215110471394456319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanH3_exact : hsum (-q11EdgeS004G000082P04AtanDown ^ 2) 3 3 = q11EdgeS004G000082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge8 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (-3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P04AtanH3 = N3.frac (8967531370156079505977442130438215110471394456319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4ea485d45cc02ddf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P04AtanH4 = N3.frac (3295082615318102463323735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_749dc66fb24c9cfe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3273709846903085235361 : Int) * (3295082615318102463323735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10787144404126042915408253141969439092812593335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH4) = N3.frac (-10787144404126042915408253141969439092812593335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10787144404126042915408253141969439092812593335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8967531370156079505977442130438215110471394456319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH4)) = N3.frac (8967531370156079505977442130438215110471394456319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8967531370156079505977442130438215110471394456319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8967531370156079505977442130438215110471394456319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH4)) = q11EdgeS004G000082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P04AtanDown ^ 2) 3 2 q11EdgeS004G000082P04AtanH4 q11EdgeS004G000082P04AtanH3 q11EdgeS004G000082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9c9c5fdc9540f723 : q11EdgeS004G000082P04AtanH2 = N3.frac (18984855394558981452701634640090557214021775398415760865434933574628167717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanH2_exact : hsum (-q11EdgeS004G000082P04AtanDown ^ 2) 2 4 = q11EdgeS004G000082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge8 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (-3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P04AtanH2 = N3.frac (18984855394558981452701634640090557214021775398415760865434933574628167717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c9c5fdc9540f723
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P04AtanH3 = N3.frac (8967531370156079505977442130438215110471394456319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4ea485d45cc02ddf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3273709846903085235361 : Int) * (8967531370156079505977442130438215110471394456319 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-29357095748892273213501722028271468034539734488110133095116714748696159 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH3) = N3.frac (-29357095748892273213501722028271468034539734488110133095116714748696159) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-29357095748892273213501722028271468034539734488110133095116714748696159 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18984855394558981452701634640090557214021775398415760865434933574628167717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH3)) = N3.frac (18984855394558981452701634640090557214021775398415760865434933574628167717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18984855394558981452701634640090557214021775398415760865434933574628167717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18984855394558981452701634640090557214021775398415760865434933574628167717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH3)) = q11EdgeS004G000082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P04AtanDown ^ 2) 2 3 q11EdgeS004G000082P04AtanH3 q11EdgeS004G000082P04AtanH2 q11EdgeS004G000082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cfc5f371b0cabd76 : q11EdgeS004G000082P04AtanH1 = N3.frac (9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanH1_exact : hsum (-q11EdgeS004G000082P04AtanDown ^ 2) 1 5 = q11EdgeS004G000082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge8 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (-3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P04AtanH1 = N3.frac (9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cfc5f371b0cabd76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P04AtanH2 = N3.frac (18984855394558981452701634640090557214021775398415760865434933574628167717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c9c5fdc9540f723
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3273709846903085235361 : Int) * (18984855394558981452701634640090557214021775398415760865434933574628167717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-62150908047198895011730572905568612891425026768172740631813200063309408480956721482767127040837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH2) = N3.frac (-62150908047198895011730572905568612891425026768172740631813200063309408480956721482767127040837) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-62150908047198895011730572905568612891425026768172740631813200063309408480956721482767127040837 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH2)) = N3.frac (9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH2)) = q11EdgeS004G000082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P04AtanDown ^ 2) 1 4 q11EdgeS004G000082P04AtanH2 q11EdgeS004G000082P04AtanH1 q11EdgeS004G000082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5ad033ad790ecf3a : q11EdgeS004G000082P04AtanH0 = N3.frac (8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanH0_exact : hsum (-q11EdgeS004G000082P04AtanDown ^ 2) 0 6 = q11EdgeS004G000082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge8 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (-3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P04AtanH0 = N3.frac (8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5ad033ad790ecf3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P04AtanH1 = N3.frac (9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cfc5f371b0cabd76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3273709846903085235361 : Int) * (9574821851674094640793933765476590341663745767458131748777690928978345994943417635066143851130043 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-31345188578168315454161679815660547110509580105205695549464519744399545541103456852922038017538206522103835828473050523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH1) = N3.frac (-31345188578168315454161679815660547110509580105205695549464519744399545541103456852922038017538206522103835828473050523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-31345188578168315454161679815660547110509580105205695549464519744399545541103456852922038017538206522103835828473050523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH1)) = N3.frac (8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P04AtanDown ^ 2)) * q11EdgeS004G000082P04AtanH1)) = q11EdgeS004G000082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P04AtanDown ^ 2) 0 5 q11EdgeS004G000082P04AtanH1 q11EdgeS004G000082P04AtanH0 q11EdgeS004G000082P04AtanH1_exact hBridge33
theorem q11EdgeS004G000082P04AtanP0_exact : (q11EdgeS004G000082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2a6276681f992b58 : q11EdgeS004G000082P04AtanP1 = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanP1_exact : (q11EdgeS004G000082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P04AtanP1 = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2a6276681f992b58
  have hBridge2 : q11EdgeS004G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge10 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3273709846903085235361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P04AtanP0 * (q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3273709846903085235361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3273709846903085235361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P04AtanP0 * (q11EdgeS004G000082P04AtanDown ^ 2)) = q11EdgeS004G000082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04AtanDown ^ 2) 0 q11EdgeS004G000082P04AtanP0 q11EdgeS004G000082P04AtanP1 q11EdgeS004G000082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b0cc93402b40a76e : q11EdgeS004G000082P04AtanP2 = N3.frac (10717176161710221770372629071139032764800321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanP2_exact : (q11EdgeS004G000082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P04AtanP2 = N3.frac (10717176161710221770372629071139032764800321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b0cc93402b40a76e
  have hBridge2 : q11EdgeS004G000082P04AtanP1 = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2a6276681f992b58
  have hBridge3 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge10 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3273709846903085235361 : Int) * (3273709846903085235361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10717176161710221770372629071139032764800321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P04AtanP1 * (q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (10717176161710221770372629071139032764800321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10717176161710221770372629071139032764800321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10717176161710221770372629071139032764800321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P04AtanP1 * (q11EdgeS004G000082P04AtanDown ^ 2)) = q11EdgeS004G000082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04AtanDown ^ 2) 1 q11EdgeS004G000082P04AtanP1 q11EdgeS004G000082P04AtanP2 q11EdgeS004G000082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_352ca09dc512bede : q11EdgeS004G000082P04AtanP3 = N3.frac (35084925131585764764915801102870157818425357298414154446453350881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanP3_exact : (q11EdgeS004G000082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P04AtanP3 = N3.frac (35084925131585764764915801102870157818425357298414154446453350881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_352ca09dc512bede
  have hBridge2 : q11EdgeS004G000082P04AtanP2 = N3.frac (10717176161710221770372629071139032764800321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b0cc93402b40a76e
  have hBridge3 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge10 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10717176161710221770372629071139032764800321 : Int) * (3273709846903085235361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (35084925131585764764915801102870157818425357298414154446453350881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P04AtanP2 * (q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (35084925131585764764915801102870157818425357298414154446453350881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35084925131585764764915801102870157818425357298414154446453350881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (35084925131585764764915801102870157818425357298414154446453350881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P04AtanP2 * (q11EdgeS004G000082P04AtanDown ^ 2)) = q11EdgeS004G000082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04AtanDown ^ 2) 2 q11EdgeS004G000082P04AtanP2 q11EdgeS004G000082P04AtanP3 q11EdgeS004G000082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d57abf4248fdf2e2 : q11EdgeS004G000082P04AtanP4 = N3.frac (114857864881129841574425927699324861584086332249962255695367880339151603378075001703041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanP4_exact : (q11EdgeS004G000082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P04AtanP4 = N3.frac (114857864881129841574425927699324861584086332249962255695367880339151603378075001703041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d57abf4248fdf2e2
  have hBridge2 : q11EdgeS004G000082P04AtanP3 = N3.frac (35084925131585764764915801102870157818425357298414154446453350881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_352ca09dc512bede
  have hBridge3 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge10 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35084925131585764764915801102870157818425357298414154446453350881 : Int) * (3273709846903085235361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (114857864881129841574425927699324861584086332249962255695367880339151603378075001703041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P04AtanP3 * (q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (114857864881129841574425927699324861584086332249962255695367880339151603378075001703041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114857864881129841574425927699324861584086332249962255695367880339151603378075001703041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (114857864881129841574425927699324861584086332249962255695367880339151603378075001703041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P04AtanP3 * (q11EdgeS004G000082P04AtanDown ^ 2)) = q11EdgeS004G000082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04AtanDown ^ 2) 3 q11EdgeS004G000082P04AtanP3 q11EdgeS004G000082P04AtanP4 q11EdgeS004G000082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac264227c85c04fb : q11EdgeS004G000082P04AtanP5 = N3.frac (376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanP5_exact : (q11EdgeS004G000082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P04AtanP5 = N3.frac (376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac264227c85c04fb
  have hBridge2 : q11EdgeS004G000082P04AtanP4 = N3.frac (114857864881129841574425927699324861584086332249962255695367880339151603378075001703041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d57abf4248fdf2e2
  have hBridge3 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge10 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114857864881129841574425927699324861584086332249962255695367880339151603378075001703041 : Int) * (3273709846903085235361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P04AtanP4 * (q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P04AtanP4 * (q11EdgeS004G000082P04AtanDown ^ 2)) = q11EdgeS004G000082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04AtanDown ^ 2) 4 q11EdgeS004G000082P04AtanP4 q11EdgeS004G000082P04AtanP5 q11EdgeS004G000082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d549bb45566e623 : q11EdgeS004G000082P04AtanP6 = N3.frac (1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanP6_exact : (q11EdgeS004G000082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P04AtanP6 = N3.frac (1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d549bb45566e623
  have hBridge2 : q11EdgeS004G000082P04AtanP5 = N3.frac (376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac264227c85c04fb
  have hBridge3 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57216342481 : Int) * (57216342481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3273709846903085235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P04AtanDown ^ 2) = (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanDown) := pow_two q11EdgeS004G000082P04AtanDown
  have hBridge10 : (q11EdgeS004G000082P04AtanDown ^ 2) = N3.frac (3273709846903085235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (376011323255618823905855380572805008635216144665192122250395814826448188199053403841461475421787257314432801 : Int) * (3273709846903085235361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P04AtanP5 * (q11EdgeS004G000082P04AtanDown ^ 2)) = N3.frac (1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P04AtanP5 * (q11EdgeS004G000082P04AtanDown ^ 2)) = q11EdgeS004G000082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P04AtanDown ^ 2) 5 q11EdgeS004G000082P04AtanP5 q11EdgeS004G000082P04AtanP6 q11EdgeS004G000082P04AtanP5_exact hBridge19
def q11EdgeS004G000082P04AtanSeries : QI := ⟨((1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519 : Rat) / (45045 * 2 ^ 507)), ((1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G000082P04AtanShifted : QI := ⟨((627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G000082P04AtanPositive : QI := ⟨((2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G000082P04AtanValue : QI := ⟨((1343729758473 : Rat) / 1099511627776), ((1343729758475 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5375107d2f99b3eb : q11EdgeS004G000082P04AtanSeries.lo = N3.frac (1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_036e7e129bb18580 : q11EdgeS004G000082P04AtanSeries.hi = N3.frac (1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanSeries_exact : atser q11EdgeS004G000082P04AtanRatio = q11EdgeS004G000082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P04AtanRatio q11EdgeS004G000082P04AtanDown q11EdgeS004G000082P04AtanUp q11EdgeS004G000082P04AtanH0 q11EdgeS004G000082P04AtanP6 q11EdgeS004G000082P04AtanSeries
    q11EdgeS004G000082P04AtanDown_exact q11EdgeS004G000082P04AtanUp_exact q11EdgeS004G000082P04AtanH0_exact q11EdgeS004G000082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P04AtanDown = N3.frac (57216342481) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082P04AtanUp = N3.frac (114432684963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082P04AtanH0 = N3.frac (8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5ad033ad790ecf3a
  have hBridge7 : q11EdgeS004G000082P04AtanP6 = N3.frac (1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d549bb45566e623
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (57216342481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57216342481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (57216342481 : Int) * (8706443705534271394660838252792187250303973400513211757534749025581131714506117968334305646665740685983173987301966465637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (498150864847395587199716036310303440234473813438878105084384132506031062228752761446003544980959194818749159060879658462663709825397 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanH0) = N3.frac (498150864847395587199716036310303440234473813438878105084384132506031062228752761446003544980959194818749159060879658462663709825397) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57216342481 : Int) * (1230951971488978393004240514785990296277841953347893633490828508661318004324054471443020821043566365249093240558133860873303476161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (70430569578375535250939639779290965212575664734343106673770735524004445772256539544583313574042504975744455726476306573969737441875595095441 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanP6) = N3.frac (70430569578375535250939639779290965212575664734343106673770735524004445772256539544583313574042504975744455726476306573969737441875595095441) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (70430569578375535250939639779290965212575664734343106673770735524004445772256539544583313574042504975744455726476306573969737441875595095441 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (70430569578375535250939639779290965212575664734343106673770735524004445772256539544583313574042504975744455726476306573969737441875595095441 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanP6) / (13 : Rat)) = N3.frac (70430569578375535250939639779290965212575664734343106673770735524004445772256539544583313574042504975744455726476306573969737441875595095441) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((498150864847395587199716036310303440234473813438878105084384132506031062228752761446003544980959194818749159060879658462663709825397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (70430569578375535250939639779290965212575664734343106673770735524004445772256539544583313574042504975744455726476306573969737441875595095441 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanH0) - ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanP6) / (13 : Rat))) = N3.frac (1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((498150864847395587199716036310303440234473813438878105084384132506031062228752761446003544980959194818749159060879658462663709825397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (70430569578375535250939639779290965212575664734343106673770735524004445772256539544583313574042504975744455726476306573969737441875595095441 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1957239188376709786364945960537626127389249434926768571067962210145682084007794122809255289271043363876242263031542219481295541565255448010891562352652746649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanH0) + ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanP6) / (13 : Rat))) = N3.frac (1957239188376709786364945960537626127389249434926768571067962210145682084007794122809255289271043363876242263031542219481295541565255448010891562352652746649) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114432684963 : Int) * 549755813888 - (57216342481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G000082P04AtanUp - q11EdgeS004G000082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1957239188376709786364945960537626127389249434926768571067962210145682084007794122809255289271043363876242263031542219481295541565255448010891562352652746649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanH0) + ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P04AtanUp - q11EdgeS004G000082P04AtanDown)) = N3.frac (1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082P04AtanSeries.lo = N3.frac (1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5375107d2f99b3eb
  have hBridge52 : q11EdgeS004G000082P04AtanSeries.hi = N3.frac (1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_036e7e129bb18580
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanH0) - ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanP6) / (13 : Rat))) = q11EdgeS004G000082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanH0) + ((q11EdgeS004G000082P04AtanDown * q11EdgeS004G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P04AtanUp - q11EdgeS004G000082P04AtanDown)) = q11EdgeS004G000082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7fbf30fa5f558777 : q11EdgeS004G000082P04AtanShifted.lo = N3.frac (627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0267da8c2cd5627 : q11EdgeS004G000082P04AtanShifted.hi = N3.frac (627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanShifted_exact : atanS q11EdgeS004G000082P04AtanReduced = q11EdgeS004G000082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P04AtanReduced q11EdgeS004G000082P04AtanRatio q11EdgeS004G000082P04AtanIndex q11EdgeS004G000082P04AtanSeries q11EdgeS004G000082P04AtanShifted
    q11EdgeS004G000082P04AtanIndex_exact q11EdgeS004G000082P04AtanRatio_exact q11EdgeS004G000082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P04AtanSeries.lo = N3.frac (1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5375107d2f99b3eb
  have hBridge9 : q11EdgeS004G000082P04AtanSeries.hi = N3.frac (1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_036e7e129bb18580
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1957239188376221702517767818078337115685578948537845421711353212416432852810612772000053551451999401513174148472060310403111060760697837730419364478641340519 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G000082P04AtanSeries.lo) = N3.frac (627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1957239188393875211590651999363625156590425359761051481631480719116684369804464639163642049812830374180501906078526399670793071024279551290246242627508928409 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G000082P04AtanSeries.hi) = N3.frac (627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P04AtanShifted.lo = N3.frac (627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fbf30fa5f558777
  have hBridge21 : q11EdgeS004G000082P04AtanShifted.hi = N3.frac (627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0267da8c2cd5627
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G000082P04AtanSeries.lo) = q11EdgeS004G000082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G000082P04AtanSeries.hi) = q11EdgeS004G000082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_52706924b7b4fcd2 : q11EdgeS004G000082P04AtanPositive.lo = N3.frac (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_035b79a882ecc725 : q11EdgeS004G000082P04AtanPositive.hi = N3.frac (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P04AtanPositive_exact : atanP q11EdgeS004G000082P04AtanMagnitude = q11EdgeS004G000082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P04AtanMagnitude q11EdgeS004G000082P04AtanReduced q11EdgeS004G000082P04AtanShifted q11EdgeS004G000082P04AtanPositive
    q11EdgeS004G000082P04AtanReduced_exact q11EdgeS004G000082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P04AtanMagnitude = N3.frac (319687399126568739331) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (319687399126568739331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203469928896568739330 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P04AtanShifted.lo = N3.frac (627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fbf30fa5f558777
  have hBridge24 : q11EdgeS004G000082P04AtanShifted.hi = N3.frac (627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0267da8c2cd5627
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (627600166301906126008595239257939526635201277920308571191740770902920282646969184734227718366807773008852504223784924292370590614854140344077146992197939721014643306943049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P04AtanShifted.hi) = N3.frac (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (627600166300222556185269953294112912369593357418984160171853155814739927625008522727790757463950239993557925257498827760125850788715419348186425945075785845882815095877047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P04AtanShifted.lo) = N3.frac (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P04AtanPositive.lo = N3.frac (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52706924b7b4fcd2
  have hBridge46 : q11EdgeS004G000082P04AtanPositive.hi = N3.frac (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_035b79a882ecc725
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P04AtanShifted.hi) = q11EdgeS004G000082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P04AtanShifted.lo) = q11EdgeS004G000082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P04AtanValue_exact : atanI q11EdgeS004G000082P04AtanArgument = q11EdgeS004G000082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P04AtanArgument q11EdgeS004G000082P04AtanMagnitude q11EdgeS004G000082P04AtanPositive q11EdgeS004G000082P04AtanValue
    q11EdgeS004G000082P04AtanMagnitude_exact q11EdgeS004G000082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P04AtanArgument = N3.frac (319687399126568739331) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (319687399126568739331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319687399126568739331 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P04AtanPositive.lo = N3.frac (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52706924b7b4fcd2
  have hBridge10 : q11EdgeS004G000082P04AtanPositive.hi = N3.frac (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_035b79a882ecc725
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1343729758473 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 340140013888601717502477484002418433618063494151501821714444682297742456352301956448401898067183848886666200871327675467417091534809686283870023412266151962030907857043456 rfl
  have hInt13 : (2199715871107822503138495657698285870939192376124116057456670157645983178557218028718971249858276132201923475512281127271378092912945187708547825173160329827750605683797431 : Int) * 1099511627776 < ((1343729758473 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1459785278258391819298598320362806222285240228553696584563324600855215879329443225738083713612752097876782171766928469535148720490451636104889541105109848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P04AtanPositive.lo) = N3.frac (1343729758473) 1099511627776 := root129_rdn_cert (1343729758473 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1343729758475 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 391319328555740023147753452210132350152248334868262208662961476523883239015027212769990361628994293928062305445028283008387802493091987813044625509429542237953751030693887 rfl
  have hInt17 : (2199715871109506072970820570122847452888805675647266591756074291347689525610567537141173002439542391128150482536966903537440074602275189429451375280408790314826231717450313 : Int) * 1099511627776 ≤ (1343729758475 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1408605963591253513653322352155092305751055387836936197614807806629075096666717969416495250050941652835386067193227861994178009532169334575714939007946457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G000082P04AtanPositive.hi) = N3.frac (1343729758475) 1099511627776 := root129_rup_cert (1343729758475 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P04AtanValue.lo = N3.frac (1343729758473) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G000082P04AtanValue.hi = N3.frac (1343729758475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1343729758473 : Int) * 1099511627776 = (1343729758473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P04AtanPositive.lo) = q11EdgeS004G000082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1343729758475 : Int) * 1099511627776 = (1343729758475 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P04AtanPositive.hi) = q11EdgeS004G000082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P04 : EV := ⟨⟨((-143703787169 : Rat) / 1099511627776), ((-71851893581 : Rat) / 549755813888)⟩, ⟨((1030655527421 : Rat) / 2199023255552), ((257663881857 : Rat) / 549755813888)⟩, ⟨((1343729758473 : Rat) / 1099511627776), ((1343729758475 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G000082P04AtU_exact : edge q11EdgeS004G000082P04U q11EdgeS004G000082Y = q11EdgeS004G000082P04 := by
  refine q11Edge082_exact q11EdgeS004G000082P04U q11EdgeS004G000082Y q11EdgeS004G000082P04LogArgument q11EdgeS004G000082P04AtanArgument q11EdgeS004G000082P04LogValue q11EdgeS004G000082P04AtanValue q11EdgeS004G000082P04
    q11EdgeS004G000082P04LogArgument_exact q11EdgeS004G000082P04AtanArgument_exact q11EdgeS004G000082P04LogValue_exact q11EdgeS004G000082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P04U = N3.frac (319687399126568739331) (212877805902500845000) := rfl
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
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (319687399126568739331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319687399126568739331 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P04LogValue.lo = N3.frac (1030655527421) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082P04LogValue.hi = N3.frac (257663881857) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1030655527421 : Int) * (2199023255552 : Int) = (1030655527421 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.lo) = N3.frac (1030655527421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (257663881857 : Int) * (549755813888 : Int) = (257663881857 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.hi) = N3.frac (257663881857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P04AtanValue.lo = N3.frac (1343729758473) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G000082P04AtanValue.hi = N3.frac (1343729758475) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1030655527421 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1168367728131 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1168367728131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (319687399126568739331 : Int) * (-1168367728131 : Int) * (468123245770484169670330941440000 : Int) = (-373512440229617351693565214820361 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.lo) - (1 : Rat))) = N3.frac (-373512440229617351693565214820361) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (1343729758473 : Int) * (365721285758190757554946048 : Int) = (244007614378907762123109375 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P04AtanValue.lo) = N3.frac (244007614378907762123109375) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-373512440229617351693565214820361 : Int) * 365721285758190757554946048 + (244007614378907762123109375 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (-61182693824615416175985214820361 : Int) * 468123245770484169670330941440000 * 365721285758190757554946048 := rfl
  have hBridge57 : ((q11EdgeS004G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P04AtanValue.lo)) = N3.frac (-61182693824615416175985214820361) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((257663881857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-292091932031 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.hi) - (1 : Rat)) = N3.frac (-292091932031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (319687399126568739331 : Int) * (-292091932031 : Int) * (117030811442621042417582735360000 : Int) = (-93378110056844884974919808411261 : Int) * 212877805902500845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.hi) - (1 : Rat))) = N3.frac (-93378110056844884974919808411261) (117030811442621042417582735360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (1343729758475 : Int) * (365721285758190757554946048 : Int) = (244007614379270941717578125 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P04AtanValue.hi) = N3.frac (244007614379270941717578125) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-93378110056844884974919808411261 : Int) * 365721285758190757554946048 + (244007614379270941717578125 : Int) * 117030811442621042417582735360000) * (117030811442621042417582735360000 : Int) = (-15295673455478183625294808411261 : Int) * 117030811442621042417582735360000 * 365721285758190757554946048 := rfl
  have hBridge77 : ((q11EdgeS004G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P04AtanValue.hi)) = N3.frac (-15295673455478183625294808411261) (117030811442621042417582735360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-143703787169 : Int) * 468123245770484169670330941440000 ≤ (-61182693824615416175985214820361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239617243547737674844999845412864 rfl
  have hInt80 : (-61182693824615416175985214820361 : Int) * 1099511627776 < ((-143703787169 : Int)+1) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228506002222746494825331096027135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P04AtanValue.lo))) = N3.frac (-143703787169) 1099511627776 := root129_rdn_cert (-143703787169 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (117030811442621042417582735360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-143703787162 : Int)-1) * 117030811442621042417582735360000 < (-15295673455478183625294808411261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100626924137780726969155624894463 rfl
  have hInt84 : (-15295673455478183625294808411261 : Int) * 1099511627776 ≤ (-143703787162 : Int) * 117030811442621042417582735360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16403887304840315448427110465536 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P04AtanValue.hi))) = N3.frac (-143703787162) 1099511627776 := root129_rup_cert (-143703787162 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P04.g.lo = N3.frac (-143703787169) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-143703787169 : Int) * 1099511627776 = (-143703787169 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P04AtanValue.lo))) = q11EdgeS004G000082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P04.g.hi = N3.frac (-71851893581) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-143703787162 : Int) * 549755813888 = (-71851893581 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P04AtanValue.hi))) = q11EdgeS004G000082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P04.l.lo = N3.frac (1030655527421) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1030655527421 : Int) * 2199023255552 = (1030655527421 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.lo) = q11EdgeS004G000082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P04.l.hi = N3.frac (257663881857) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (257663881857 : Int) * 549755813888 = (257663881857 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P04LogValue.hi) = q11EdgeS004G000082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P04.a.lo = N3.frac (1343729758473) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1343729758473 : Int) * 1099511627776 = (1343729758473 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G000082P04AtanValue.lo = q11EdgeS004G000082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P04.a.hi = N3.frac (1343729758475) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1343729758475 : Int) * 1099511627776 = (1343729758475 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G000082P04AtanValue.hi = q11EdgeS004G000082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P04_exact : edge (q11EdgeS004G000082X - pinnedEdge 4) q11EdgeS004G000082Y = q11EdgeS004G000082P04 := by
  rw [q11EdgeS004G000082P04U_exact]
  exact q11EdgeS004G000082P04AtU_exact

end Li2Lean.P0.Q11Data
end
