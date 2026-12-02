/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082P02U : Rat := ((9531479271834744756461 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082P02LogArgument : Rat := ((90870096421714804175887228448301134201244521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082P02AtanArgument : Rat := ((9531479271834744756461 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082P02U_exact : q11EdgeS000G016082X - pinnedEdge 2 = q11EdgeS000G016082P02U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (16 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (9531479271834744756461 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 2) = N3.frac (9531479271834744756461) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P02U = N3.frac (9531479271834744756461) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531479271834744756461 : Int) * 5000800873831521445000 = (9531479271834744756461 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 2) = q11EdgeS000G016082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P02LogArgument_exact : q11EdgeS000G016082P02U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P02LogArgument := by
  have hBridge1 : q11EdgeS000G016082P02U = N3.frac (9531479271834744756461) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531479271834744756461 : Int) * (9531479271834744756461 : Int) * (25008009379714108465839870883494888025000000 : Int) = (90849097109415396127264728448301134201244521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082P02U * q11EdgeS000G016082P02U) = N3.frac (90849097109415396127264728448301134201244521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02U ^ 2) = (q11EdgeS000G016082P02U * q11EdgeS000G016082P02U) := pow_two q11EdgeS000G016082P02U
  have hBridge8 : (q11EdgeS000G016082P02U ^ 2) = N3.frac (90849097109415396127264728448301134201244521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90849097109415396127264728448301134201244521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (90870096421714804175887228448301134201244521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P02U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (90870096421714804175887228448301134201244521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P02LogArgument = N3.frac (90870096421714804175887228448301134201244521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90870096421714804175887228448301134201244521 : Int) * 25008009379714108465839870883494888025000000 = (90870096421714804175887228448301134201244521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082P02U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P02AtanArgument_exact : q11EdgeS000G016082P02U / q11EdgeS000G016082Y = q11EdgeS000G016082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P02U = N3.frac (9531479271834744756461) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531479271834744756461 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (9531479271834744756461 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P02U / q11EdgeS000G016082Y) = N3.frac (9531479271834744756461) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P02AtanArgument = N3.frac (9531479271834744756461) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531479271834744756461 : Int) * 144911394650000000000 = (9531479271834744756461 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P02U / q11EdgeS000G016082Y) = q11EdgeS000G016082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P02LogK : Int := 2
def q11EdgeS000G016082P02LogDown : Rat := ((124850910407 : Rat) / 137438953472)
def q11EdgeS000G016082P02LogUp : Rat := ((998807283257 : Rat) / 1099511627776)
def q11EdgeS000G016082P02LogY : Rat := ((-12588043065 : Rat) / 262289863879)
theorem q11EdgeS000G016082P02LogK_exact : logRed q11EdgeS000G016082P02LogArgument = q11EdgeS000G016082P02LogK := by
  have hBridge1 : q11EdgeS000G016082P02LogArgument = N3.frac (90870096421714804175887228448301134201244521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6899285904786570899123137862988324474662119 : Int) * 90870096421714804175887228448301134201244521 + (25069519364363767075505973772247513210269311 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P02LogArgument.num = (90870096421714804175887228448301134201244521 : Int) ∧ q11EdgeS000G016082P02LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (-6899285904786570899123137862988324474662119) (25069519364363767075505973772247513210269311) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90870096421714804175887228448301134201244521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90870096421714804175887228448301134201244521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90870096421714804175887228448301134201244521 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100032037518856433863359483533979552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90870096421714804175887228448301134201244521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (90870096421714804175887228448301134201244521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P02LogArgument / pow2z (2 : Int)) = N3.frac (90870096421714804175887228448301134201244521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100032037518856433863359483533979552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100032037518856433863359483533979552099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90870096421714804175887228448301134201244521 : Int) * 3 ≤ (4 : Int) * 100032037518856433863359483533979552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127517860810281322925776248791014805796266437 rfl
  have hBridge42 : (q11EdgeS000G016082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100032037518856433863359483533979552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100032037518856433863359483533979552099999999 rfl
  have hInt45 : (2 : Int) * 100032037518856433863359483533979552100000000 ≤ (90870096421714804175887228448301134201244521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72546214227431544800942718276944298403733563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90870096421714804175887228448301134201244521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G016082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G016082P02LogDown_exact : rdn (q11EdgeS000G016082P02LogArgument / pow2z q11EdgeS000G016082P02LogK) = q11EdgeS000G016082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogArgument = N3.frac (90870096421714804175887228448301134201244521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100032037518856433863359483533979552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90870096421714804175887228448301134201244521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (90870096421714804175887228448301134201244521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P02LogArgument / pow2z q11EdgeS000G016082P02LogK) = N3.frac (90870096421714804175887228448301134201244521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100032037518856433863359483533979552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998807283256 : Int) * 100032037518856433863359483533979552100000000 ≤ (90870096421714804175887228448301134201244521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30459713708322690323372332180679212111415296 rfl
  have hInt18 : (90870096421714804175887228448301134201244521 : Int) * 1099511627776 < ((998807283256 : Int)+1) * 100032037518856433863359483533979552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69572323810533743539987151353300339988584703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P02LogArgument / pow2z q11EdgeS000G016082P02LogK)) = N3.frac (998807283256) 1099511627776 := root129_rdn_cert (998807283256 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P02LogDown = N3.frac (124850910407) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998807283256 : Int) * 137438953472 = (124850910407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P02LogArgument / pow2z q11EdgeS000G016082P02LogK)) = q11EdgeS000G016082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P02LogUp_exact : rup (q11EdgeS000G016082P02LogArgument / pow2z q11EdgeS000G016082P02LogK) = q11EdgeS000G016082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogArgument = N3.frac (90870096421714804175887228448301134201244521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100032037518856433863359483533979552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90870096421714804175887228448301134201244521 : Int) * 1 * (100032037518856433863359483533979552100000000 : Int) = (90870096421714804175887228448301134201244521 : Int) * 25008009379714108465839870883494888025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P02LogArgument / pow2z q11EdgeS000G016082P02LogK) = N3.frac (90870096421714804175887228448301134201244521) (100032037518856433863359483533979552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100032037518856433863359483533979552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998807283257 : Int)-1) * 100032037518856433863359483533979552100000000 < (90870096421714804175887228448301134201244521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30459713708322690323372332180679212111415295 rfl
  have hInt18 : (90870096421714804175887228448301134201244521 : Int) * 1099511627776 ≤ (998807283257 : Int) * 100032037518856433863359483533979552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69572323810533743539987151353300339988584704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P02LogArgument / pow2z q11EdgeS000G016082P02LogK)) = N3.frac (998807283257) 1099511627776 := root129_rup_cert (998807283257 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P02LogUp = N3.frac (998807283257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998807283257 : Int) * 1099511627776 = (998807283257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P02LogArgument / pow2z q11EdgeS000G016082P02LogK)) = q11EdgeS000G016082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P02LogY_exact : logCoordinate q11EdgeS000G016082P02LogDown = q11EdgeS000G016082P02LogY := by
  have hBridge1 : q11EdgeS000G016082P02LogDown = N3.frac (124850910407) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((124850910407 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-12588043065 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P02LogDown - (1 : Rat)) = N3.frac (-12588043065) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((124850910407 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (262289863879 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P02LogDown + (1 : Rat)) = N3.frac (262289863879) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12588043065 : Int) * 137438953472 * (262289863879 : Int) = (-12588043065 : Int) * 137438953472 * (262289863879 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P02LogDown - (1 : Rat)) / (q11EdgeS000G016082P02LogDown + (1 : Rat))) = N3.frac (-12588043065) (262289863879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P02LogDown = ((q11EdgeS000G016082P02LogDown - (1 : Rat)) / (q11EdgeS000G016082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P02LogDown = N3.frac (-12588043065) (262289863879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt23 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12588043065 : Int) * 262289863879 = (-12588043065 : Int) * 262289863879 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P02LogDown = q11EdgeS000G016082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P02LogH0 : Rat := ((118751628691010734806443848108110562636762165543186954557896805983639603816710454913858212359358908576508842699628252 : Rat) / 118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477)
def q11EdgeS000G016082P02LogH1 : Rat := ((1727203664618077054192637972985901376518917597922075330975970679283914504449634461635094099117 : Rat) / 5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191)
def q11EdgeS000G016082P02LogH2 : Rat := ((25112790694978369156734107575283417370075765746584106142165220391799392 : Rat) / 125357342228915923421846413873454203113597522291483767612302064075197585)
def q11EdgeS000G016082P02LogH3 : Rat := ((52155187139700170603631973320387162171153771991 : Rat) / 364432211132790626478042971498206138757564801837)
def q11EdgeS000G016082P02LogH4 : Rat := ((758181829084164489541076 : Rat) / 6810801296672770543737459)
def q11EdgeS000G016082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P02LogP1 : Rat := ((158458828206294594225 : Rat) / 68795972693664348926641)
def q11EdgeS000G016082P02LogP2 : Rat := ((25109200236511983289815596206457403350625 : Rat) / 4732885858867410733481077551924755048799542881)
def q11EdgeS000G016082P02LogP3 : Rat := ((3978774446674903954165277333118975161350889916464339775140625 : Rat) / 325603486308872528368432243827153774321032525432425370421563802792721)
def q11EdgeS000G016082P02LogP4 : Rat := ((630471936517253437579193776216372274649142047478692922722222093282662976687890625 : Rat) / 22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161)
def q11EdgeS000G016082P02LogP5 : Rat := ((99903844277477333811846960581026771419799134249279048435460523283637537129031527232946530955556640625 : Rat) / 1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201)
def q11EdgeS000G016082P02LogP6 : Rat := ((15830646097513188129129816774381542466667754852464707390999629455579365462076990884394720659635967015652646186738525390625 : Rat) / 106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841)
theorem q11EdgeS000G016082P02LogH6_exact : hsum (q11EdgeS000G016082P02LogY ^ 2) 6 0 = q11EdgeS000G016082P02LogH6 := by
  have hBridge1 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt2 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge6 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge8 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P02LogH5_exact : hsum (q11EdgeS000G016082P02LogY ^ 2) 5 1 = q11EdgeS000G016082P02LogH5 := by
  have hBridge1 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt2 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge6 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge8 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158458828206294594225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 68795972693664348926641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH6)) = q11EdgeS000G016082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 5 0 q11EdgeS000G016082P02LogH6 q11EdgeS000G016082P02LogH5 q11EdgeS000G016082P02LogH6_exact hBridge32
theorem q11EdgeS000G016082P02LogH4_exact : hsum (q11EdgeS000G016082P02LogY ^ 2) 4 2 = q11EdgeS000G016082P02LogH4 := by
  have hBridge1 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt2 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge6 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge8 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogH4 = N3.frac (758181829084164489541076) (6810801296672770543737459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (756755699630307838193051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158458828206294594225 : Int) * (1 : Int) * (756755699630307838193051 : Int) = (158458828206294594225 : Int) * 68795972693664348926641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH5) = N3.frac (158458828206294594225) (756755699630307838193051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (756755699630307838193051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6810801296672770543737459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 756755699630307838193051 + (158458828206294594225 : Int) * 9) * (6810801296672770543737459 : Int) = (758181829084164489541076 : Int) * 9 * 756755699630307838193051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH5)) = N3.frac (758181829084164489541076) (6810801296672770543737459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6810801296672770543737459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6810801296672770543737459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (758181829084164489541076 : Int) * 6810801296672770543737459 = (758181829084164489541076 : Int) * 6810801296672770543737459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH5)) = q11EdgeS000G016082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 4 1 q11EdgeS000G016082P02LogH5 q11EdgeS000G016082P02LogH4 q11EdgeS000G016082P02LogH5_exact hBridge32
theorem q11EdgeS000G016082P02LogH3_exact : hsum (q11EdgeS000G016082P02LogY ^ 2) 3 3 = q11EdgeS000G016082P02LogH3 := by
  have hBridge1 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt2 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge6 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge8 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogH3 = N3.frac (52155187139700170603631973320387162171153771991) (364432211132790626478042971498206138757564801837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P02LogH4 = N3.frac (758181829084164489541076) (6810801296672770543737459) := rfl
  have hInt19 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6810801296672770543737459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52061744447541518068291853071172305536794971691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158458828206294594225 : Int) * (758181829084164489541076 : Int) * (52061744447541518068291853071172305536794971691 : Int) = (13348956022664647905731464173550947765542900 : Int) * 68795972693664348926641 * 6810801296672770543737459 := rfl
  have hBridge23 : ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH4) = N3.frac (13348956022664647905731464173550947765542900) (52061744447541518068291853071172305536794971691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52061744447541518068291853071172305536794971691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364432211132790626478042971498206138757564801837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52061744447541518068291853071172305536794971691 + (13348956022664647905731464173550947765542900 : Int) * 7) * (364432211132790626478042971498206138757564801837 : Int) = (52155187139700170603631973320387162171153771991 : Int) * 7 * 52061744447541518068291853071172305536794971691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH4)) = N3.frac (52155187139700170603631973320387162171153771991) (364432211132790626478042971498206138757564801837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364432211132790626478042971498206138757564801837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364432211132790626478042971498206138757564801837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52155187139700170603631973320387162171153771991 : Int) * 364432211132790626478042971498206138757564801837 = (52155187139700170603631973320387162171153771991 : Int) * 364432211132790626478042971498206138757564801837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH4)) = q11EdgeS000G016082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 3 2 q11EdgeS000G016082P02LogH4 q11EdgeS000G016082P02LogH3 q11EdgeS000G016082P02LogH4_exact hBridge32
theorem q11EdgeS000G016082P02LogH2_exact : hsum (q11EdgeS000G016082P02LogY ^ 2) 2 4 = q11EdgeS000G016082P02LogH2 := by
  have hBridge1 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt2 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge6 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge8 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogH2 = N3.frac (25112790694978369156734107575283417370075765746584106142165220391799392) (125357342228915923421846413873454203113597522291483767612302064075197585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P02LogH3 = N3.frac (52155187139700170603631973320387162171153771991) (364432211132790626478042971498206138757564801837) := rfl
  have hInt19 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364432211132790626478042971498206138757564801837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25071468445783184684369282774690840622719504458296753522460412815039517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158458828206294594225 : Int) * (52155187139700170603631973320387162171153771991 : Int) * (25071468445783184684369282774690840622719504458296753522460412815039517 : Int) = (8264449839036894472964960118515349471252257657470523940961515351975 : Int) * 68795972693664348926641 * 364432211132790626478042971498206138757564801837 := rfl
  have hBridge23 : ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH3) = N3.frac (8264449839036894472964960118515349471252257657470523940961515351975) (25071468445783184684369282774690840622719504458296753522460412815039517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25071468445783184684369282774690840622719504458296753522460412815039517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125357342228915923421846413873454203113597522291483767612302064075197585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25071468445783184684369282774690840622719504458296753522460412815039517 + (8264449839036894472964960118515349471252257657470523940961515351975 : Int) * 5) * (125357342228915923421846413873454203113597522291483767612302064075197585 : Int) = (25112790694978369156734107575283417370075765746584106142165220391799392 : Int) * 5 * 25071468445783184684369282774690840622719504458296753522460412815039517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH3)) = N3.frac (25112790694978369156734107575283417370075765746584106142165220391799392) (125357342228915923421846413873454203113597522291483767612302064075197585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125357342228915923421846413873454203113597522291483767612302064075197585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125357342228915923421846413873454203113597522291483767612302064075197585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25112790694978369156734107575283417370075765746584106142165220391799392 : Int) * 125357342228915923421846413873454203113597522291483767612302064075197585 = (25112790694978369156734107575283417370075765746584106142165220391799392 : Int) * 125357342228915923421846413873454203113597522291483767612302064075197585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH3)) = q11EdgeS000G016082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 2 3 q11EdgeS000G016082P02LogH3 q11EdgeS000G016082P02LogH2 q11EdgeS000G016082P02LogH3_exact hBridge32
theorem q11EdgeS000G016082P02LogH1_exact : hsum (q11EdgeS000G016082P02LogY ^ 2) 1 5 = q11EdgeS000G016082P02LogH1 := by
  have hBridge1 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt2 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge6 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge8 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogH1 = N3.frac (1727203664618077054192637972985901376518917597922075330975970679283914504449634461635094099117) (5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P02LogH2 = N3.frac (25112790694978369156734107575283417370075765746584106142165220391799392) (125357342228915923421846413873454203113597522291483767612302064075197585) := rfl
  have hInt19 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125357342228915923421846413873454203113597522291483767612302064075197585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1724816058586167327695714760943293746379263014319792915447022984546667382386994545380949072397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158458828206294594225 : Int) * (25112790694978369156734107575283417370075765746584106142165220391799392 : Int) * (1724816058586167327695714760943293746379263014319792915447022984546667382386994545380949072397 : Int) = (795868677303242165641070680869210046551527867427471842982564912415707354213305418048342240 : Int) * 68795972693664348926641 * 125357342228915923421846413873454203113597522291483767612302064075197585 := rfl
  have hBridge23 : ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH2) = N3.frac (795868677303242165641070680869210046551527867427471842982564912415707354213305418048342240) (1724816058586167327695714760943293746379263014319792915447022984546667382386994545380949072397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1724816058586167327695714760943293746379263014319792915447022984546667382386994545380949072397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1724816058586167327695714760943293746379263014319792915447022984546667382386994545380949072397 + (795868677303242165641070680869210046551527867427471842982564912415707354213305418048342240 : Int) * 3) * (5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191 : Int) = (1727203664618077054192637972985901376518917597922075330975970679283914504449634461635094099117 : Int) * 3 * 1724816058586167327695714760943293746379263014319792915447022984546667382386994545380949072397 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH2)) = N3.frac (1727203664618077054192637972985901376518917597922075330975970679283914504449634461635094099117) (5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1727203664618077054192637972985901376518917597922075330975970679283914504449634461635094099117 : Int) * 5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191 = (1727203664618077054192637972985901376518917597922075330975970679283914504449634461635094099117 : Int) * 5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH2)) = q11EdgeS000G016082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 1 4 q11EdgeS000G016082P02LogH2 q11EdgeS000G016082P02LogH1 q11EdgeS000G016082P02LogH2_exact hBridge32
theorem q11EdgeS000G016082P02LogH0_exact : hsum (q11EdgeS000G016082P02LogY ^ 2) 0 6 = q11EdgeS000G016082P02LogH0 := by
  have hBridge1 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt2 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge6 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge8 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P02LogH0 = N3.frac (118751628691010734806443848108110562636762165543186954557896805983639603816710454913858212359358908576508842699628252) (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P02LogH1 = N3.frac (1727203664618077054192637972985901376518917597922075330975970679283914504449634461635094099117) (5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191) := rfl
  have hInt19 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158458828206294594225 : Int) * (1727203664618077054192637972985901376518917597922075330975970679283914504449634461635094099117 : Int) * (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 : Int) = (91230222922999445585792364974031726088742479503382113724570214525087805378554206028045757609461240691011148599775 : Int) * 68795972693664348926641 * 5174448175758501983087144282829881239137789042959378746341068953640002147160983636142847217191 := rfl
  have hBridge23 : ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH1) = N3.frac (91230222922999445585792364974031726088742479503382113724570214525087805378554206028045757609461240691011148599775) (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 + (91230222922999445585792364974031726088742479503382113724570214525087805378554206028045757609461240691011148599775 : Int) * 1) * (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 : Int) = (118751628691010734806443848108110562636762165543186954557896805983639603816710454913858212359358908576508842699628252 : Int) * 1 * 118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH1)) = N3.frac (118751628691010734806443848108110562636762165543186954557896805983639603816710454913858212359358908576508842699628252) (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118751628691010734806443848108110562636762165543186954557896805983639603816710454913858212359358908576508842699628252 : Int) * 118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 = (118751628691010734806443848108110562636762165543186954557896805983639603816710454913858212359358908576508842699628252 : Int) * 118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P02LogY ^ 2) * q11EdgeS000G016082P02LogH1)) = q11EdgeS000G016082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 0 5 q11EdgeS000G016082P02LogH1 q11EdgeS000G016082P02LogH0 q11EdgeS000G016082P02LogH1_exact hBridge32
theorem q11EdgeS000G016082P02LogP0_exact : (q11EdgeS000G016082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P02LogP0 := by
  have hBridge1 : q11EdgeS000G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P02LogP1_exact : (q11EdgeS000G016082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P02LogP1 := by
  have hBridge1 : q11EdgeS000G016082P02LogP1 = N3.frac (158458828206294594225) (68795972693664348926641) := rfl
  have hBridge2 : q11EdgeS000G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt4 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge8 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge10 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (158458828206294594225 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 1 * 68795972693664348926641 := rfl
  have hBridge15 : (q11EdgeS000G016082P02LogP0 * (q11EdgeS000G016082P02LogY ^ 2)) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158458828206294594225 : Int) * 68795972693664348926641 = (158458828206294594225 : Int) * 68795972693664348926641 := rfl
  have hBridge19 : (q11EdgeS000G016082P02LogP0 * (q11EdgeS000G016082P02LogY ^ 2)) = q11EdgeS000G016082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 0 q11EdgeS000G016082P02LogP0 q11EdgeS000G016082P02LogP1 q11EdgeS000G016082P02LogP0_exact hBridge19
theorem q11EdgeS000G016082P02LogP2_exact : (q11EdgeS000G016082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P02LogP2 := by
  have hBridge1 : q11EdgeS000G016082P02LogP2 = N3.frac (25109200236511983289815596206457403350625) (4732885858867410733481077551924755048799542881) := rfl
  have hBridge2 : q11EdgeS000G016082P02LogP1 = N3.frac (158458828206294594225) (68795972693664348926641) := rfl
  have hBridge3 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt4 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge8 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge10 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge9.trans hBridge8
  have hInt11 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4732885858867410733481077551924755048799542881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158458828206294594225 : Int) * (158458828206294594225 : Int) * (4732885858867410733481077551924755048799542881 : Int) = (25109200236511983289815596206457403350625 : Int) * 68795972693664348926641 * 68795972693664348926641 := rfl
  have hBridge15 : (q11EdgeS000G016082P02LogP1 * (q11EdgeS000G016082P02LogY ^ 2)) = N3.frac (25109200236511983289815596206457403350625) (4732885858867410733481077551924755048799542881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4732885858867410733481077551924755048799542881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4732885858867410733481077551924755048799542881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25109200236511983289815596206457403350625 : Int) * 4732885858867410733481077551924755048799542881 = (25109200236511983289815596206457403350625 : Int) * 4732885858867410733481077551924755048799542881 := rfl
  have hBridge19 : (q11EdgeS000G016082P02LogP1 * (q11EdgeS000G016082P02LogY ^ 2)) = q11EdgeS000G016082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 1 q11EdgeS000G016082P02LogP1 q11EdgeS000G016082P02LogP2 q11EdgeS000G016082P02LogP1_exact hBridge19
theorem q11EdgeS000G016082P02LogP3_exact : (q11EdgeS000G016082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P02LogP3 := by
  have hBridge1 : q11EdgeS000G016082P02LogP3 = N3.frac (3978774446674903954165277333118975161350889916464339775140625) (325603486308872528368432243827153774321032525432425370421563802792721) := rfl
  have hBridge2 : q11EdgeS000G016082P02LogP2 = N3.frac (25109200236511983289815596206457403350625) (4732885858867410733481077551924755048799542881) := rfl
  have hBridge3 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt4 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge8 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge10 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge9.trans hBridge8
  have hInt11 : (4732885858867410733481077551924755048799542881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (325603486308872528368432243827153774321032525432425370421563802792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25109200236511983289815596206457403350625 : Int) * (158458828206294594225 : Int) * (325603486308872528368432243827153774321032525432425370421563802792721 : Int) = (3978774446674903954165277333118975161350889916464339775140625 : Int) * 4732885858867410733481077551924755048799542881 * 68795972693664348926641 := rfl
  have hBridge15 : (q11EdgeS000G016082P02LogP2 * (q11EdgeS000G016082P02LogY ^ 2)) = N3.frac (3978774446674903954165277333118975161350889916464339775140625) (325603486308872528368432243827153774321032525432425370421563802792721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (325603486308872528368432243827153774321032525432425370421563802792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (325603486308872528368432243827153774321032525432425370421563802792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3978774446674903954165277333118975161350889916464339775140625 : Int) * 325603486308872528368432243827153774321032525432425370421563802792721 = (3978774446674903954165277333118975161350889916464339775140625 : Int) * 325603486308872528368432243827153774321032525432425370421563802792721 := rfl
  have hBridge19 : (q11EdgeS000G016082P02LogP2 * (q11EdgeS000G016082P02LogY ^ 2)) = q11EdgeS000G016082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 2 q11EdgeS000G016082P02LogP2 q11EdgeS000G016082P02LogP3 q11EdgeS000G016082P02LogP2_exact hBridge19
theorem q11EdgeS000G016082P02LogP4_exact : (q11EdgeS000G016082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P02LogP4 := by
  have hBridge1 : q11EdgeS000G016082P02LogP4 = N3.frac (630471936517253437579193776216372274649142047478692922722222093282662976687890625) (22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161) := rfl
  have hBridge2 : q11EdgeS000G016082P02LogP3 = N3.frac (3978774446674903954165277333118975161350889916464339775140625) (325603486308872528368432243827153774321032525432425370421563802792721) := rfl
  have hBridge3 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt4 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge8 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge10 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge9.trans hBridge8
  have hInt11 : (325603486308872528368432243827153774321032525432425370421563802792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3978774446674903954165277333118975161350889916464339775140625 : Int) * (158458828206294594225 : Int) * (22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161 : Int) = (630471936517253437579193776216372274649142047478692922722222093282662976687890625 : Int) * 325603486308872528368432243827153774321032525432425370421563802792721 * 68795972693664348926641 := rfl
  have hBridge15 : (q11EdgeS000G016082P02LogP3 * (q11EdgeS000G016082P02LogY ^ 2)) = N3.frac (630471936517253437579193776216372274649142047478692922722222093282662976687890625) (22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (630471936517253437579193776216372274649142047478692922722222093282662976687890625 : Int) * 22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161 = (630471936517253437579193776216372274649142047478692922722222093282662976687890625 : Int) * 22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161 := rfl
  have hBridge19 : (q11EdgeS000G016082P02LogP3 * (q11EdgeS000G016082P02LogY ^ 2)) = q11EdgeS000G016082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 3 q11EdgeS000G016082P02LogP3 q11EdgeS000G016082P02LogP4 q11EdgeS000G016082P02LogP3_exact hBridge19
theorem q11EdgeS000G016082P02LogP5_exact : (q11EdgeS000G016082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P02LogP5 := by
  have hBridge1 : q11EdgeS000G016082P02LogP5 = N3.frac (99903844277477333811846960581026771419799134249279048435460523283637537129031527232946530955556640625) (1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201) := rfl
  have hBridge2 : q11EdgeS000G016082P02LogP4 = N3.frac (630471936517253437579193776216372274649142047478692922722222093282662976687890625) (22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161) := rfl
  have hBridge3 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt4 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge8 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge10 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge9.trans hBridge8
  have hInt11 : (22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (630471936517253437579193776216372274649142047478692922722222093282662976687890625 : Int) * (158458828206294594225 : Int) * (1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201 : Int) = (99903844277477333811846960581026771419799134249279048435460523283637537129031527232946530955556640625 : Int) * 22400208553067108151892399492770048654276143043114193707104194604502173797233695394557780161 * 68795972693664348926641 := rfl
  have hBridge15 : (q11EdgeS000G016082P02LogP4 * (q11EdgeS000G016082P02LogY ^ 2)) = N3.frac (99903844277477333811846960581026771419799134249279048435460523283637537129031527232946530955556640625) (1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99903844277477333811846960581026771419799134249279048435460523283637537129031527232946530955556640625 : Int) * 1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201 = (99903844277477333811846960581026771419799134249279048435460523283637537129031527232946530955556640625 : Int) * 1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201 := rfl
  have hBridge19 : (q11EdgeS000G016082P02LogP4 * (q11EdgeS000G016082P02LogY ^ 2)) = q11EdgeS000G016082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 4 q11EdgeS000G016082P02LogP4 q11EdgeS000G016082P02LogP5 q11EdgeS000G016082P02LogP4_exact hBridge19
theorem q11EdgeS000G016082P02LogP6_exact : (q11EdgeS000G016082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P02LogP6 := by
  have hBridge1 : q11EdgeS000G016082P02LogP6 = N3.frac (15830646097513188129129816774381542466667754852464707390999629455579365462076990884394720659635967015652646186738525390625) (106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841) := rfl
  have hBridge2 : q11EdgeS000G016082P02LogP5 = N3.frac (99903844277477333811846960581026771419799134249279048435460523283637537129031527232946530955556640625) (1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201) := rfl
  have hBridge3 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hInt4 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge8 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge10 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge9.trans hBridge8
  have hInt11 : (1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99903844277477333811846960581026771419799134249279048435460523283637537129031527232946530955556640625 : Int) * (158458828206294594225 : Int) * (106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841 : Int) = (15830646097513188129129816774381542466667754852464707390999629455579365462076990884394720659635967015652646186738525390625 : Int) * 1541044135949191368322831892768006894943810689138747694080158906092396311835479229971820345477265549815815994169201 * 68795972693664348926641 := rfl
  have hBridge15 : (q11EdgeS000G016082P02LogP5 * (q11EdgeS000G016082P02LogY ^ 2)) = N3.frac (15830646097513188129129816774381542466667754852464707390999629455579365462076990884394720659635967015652646186738525390625) (106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15830646097513188129129816774381542466667754852464707390999629455579365462076990884394720659635967015652646186738525390625 : Int) * 106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841 = (15830646097513188129129816774381542466667754852464707390999629455579365462076990884394720659635967015652646186738525390625 : Int) * 106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841 := rfl
  have hBridge19 : (q11EdgeS000G016082P02LogP5 * (q11EdgeS000G016082P02LogY ^ 2)) = q11EdgeS000G016082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02LogY ^ 2) 5 q11EdgeS000G016082P02LogP5 q11EdgeS000G016082P02LogP6 q11EdgeS000G016082P02LogP5_exact hBridge19
def q11EdgeS000G016082P02LogPositive : QI := ⟨((1418628193807 : Rat) / 1099511627776), ((1418628193809 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P02LogPositive_exact : logPos q11EdgeS000G016082P02LogArgument q11EdgeS000G016082P02LogK = q11EdgeS000G016082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P02LogArgument q11EdgeS000G016082P02LogK q11EdgeS000G016082P02LogDown q11EdgeS000G016082P02LogUp q11EdgeS000G016082P02LogY q11EdgeS000G016082P02LogH0 q11EdgeS000G016082P02LogP6 q11EdgeS000G016082P02LogPositive
    q11EdgeS000G016082P02LogDown_exact q11EdgeS000G016082P02LogUp_exact q11EdgeS000G016082P02LogY_exact q11EdgeS000G016082P02LogH0_exact q11EdgeS000G016082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P02LogDown = N3.frac (124850910407) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G016082P02LogUp = N3.frac (998807283257) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082P02LogY = N3.frac (-12588043065) (262289863879) := rfl
  have hBridge7 : q11EdgeS000G016082P02LogH0 = N3.frac (118751628691010734806443848108110562636762165543186954557896805983639603816710454913858212359358908576508842699628252) (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477) := rfl
  have hBridge8 : q11EdgeS000G016082P02LogP6 = N3.frac (15830646097513188129129816774381542466667754852464707390999629455579365462076990884394720659635967015652646186738525390625) (106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (124850910407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124850910406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (262289863879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262289863878 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12588043065 : Int) * 1 < (0 : Int) * 262289863879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12588043064 rfl
  have hBridge16 : q11EdgeS000G016082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082P02LogY) = N3.frac (12588043065) (262289863879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12588043065) (262289863879))
  have hInt18 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12588043065 : Int) * (118751628691010734806443848108110562636762165543186954557896805983639603816710454913858212359358908576508842699628252 : Int) * (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 : Int) = (-1494850616001332708120809599489214538252942092020296501321003029548005018284289573091388042483525196952491159256231295666672380 : Int) * 262289863879 * 118660398468087735360858055743136530910673423063683572444172235769114516011331900707830166601749447335817831551028477 := rfl
  have hBridge22 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0) = N3.frac (-1494850616001332708120809599489214538252942092020296501321003029548005018284289573091388042483525196952491159256231295666672380) (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1494850616001332708120809599489214538252942092020296501321003029548005018284289573091388042483525196952491159256231295666672380 : Int) * (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 : Int) = (-2989701232002665416241619198978429076505884184040593002642006059096010036568579146182776084967050393904982318512462591333344760 : Int) * 1 * 31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) = N3.frac (-2989701232002665416241619198978429076505884184040593002642006059096010036568579146182776084967050393904982318512462591333344760) (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27807349819241069819188175597206678703279080963571327225690132741572849926299594406323166920375401304800765844327036466712480783146359784670726979239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12588043065 : Int) * (15830646097513188129129816774381542466667754852464707390999629455579365462076990884394720659635967015652646186738525390625 : Int) * (27807349819241069819188175597206678703279080963571327225690132741572849926299594406323166920375401304800765844327036466712480783146359784670726979239 : Int) = (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625 : Int) * 262289863879 * 106017630296492140028193100670554481984924027730431605931490959403918315403044742019049507397969414860633215481264863288600161998890583841 := rfl
  have hBridge32 : ((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) = N3.frac (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625) (27807349819241069819188175597206678703279080963571327225690132741572849926299594406323166920375401304800765844327036466712480783146359784670726979239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (262289863879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12588043065 : Int) * (-12588043065 : Int) * (68795972693664348926641 : Int) = (158458828206294594225 : Int) * 262289863879 * 262289863879 := rfl
  have hBridge37 : (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) = N3.frac (158458828206294594225) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082P02LogY ^ 2) = (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogY) := pow_two q11EdgeS000G016082P02LogY
  have hBridge39 : (q11EdgeS000G016082P02LogY ^ 2) = N3.frac (158458828206294594225) (68795972693664348926641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 68795972693664348926641 - (158458828206294594225 : Int) * 1) * (68795972693664348926641 : Int) = (68637513865458054332416 : Int) * 1 * 68795972693664348926641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2)) = N3.frac (68637513865458054332416) (68795972693664348926641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27807349819241069819188175597206678703279080963571327225690132741572849926299594406323166920375401304800765844327036466712480783146359784670726979239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68795972693664348926641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (27743300720211683605371899379877405638479684719228596495372493170422944973834002394535192321299990160069543187537120857239534778496127950831394750464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68637513865458054332416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625 : Int) * 68795972693664348926641 * (27743300720211683605371899379877405638479684719228596495372493170422944973834002394535192321299990160069543187537120857239534778496127950831394750464 : Int) = (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625 : Int) * 27807349819241069819188175597206678703279080963571327225690132741572849926299594406323166920375401304800765844327036466712480783146359784670726979239 * (68637513865458054332416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))) = N3.frac (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625) (27743300720211683605371899379877405638479684719228596495372493170422944973834002394535192321299990160069543187537120857239534778496127950831394750464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27743300720211683605371899379877405638479684719228596495372493170422944973834002394535192321299990160069543187537120857239534778496127950831394750464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625 : Int) * (13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232 : Int) = (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625 : Int) * 1 * 27743300720211683605371899379877405638479684719228596495372493170422944973834002394535192321299990160069543187537120857239534778496127950831394750464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2)))) = N3.frac (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625) (13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G016082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G016082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G016082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998807283257 : Int) * 137438953472 - (124850910407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G016082P02LogUp - q11EdgeS000G016082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998807283256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (124850910407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (998807283256 : Int) = (1 : Int) * 1099511627776 * (124850910407 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082P02LogUp - q11EdgeS000G016082P02LogDown) / q11EdgeS000G016082P02LogDown) = N3.frac (1) (998807283256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2989701232002665416241619198978429076505884184040593002642006059096010036568579146182776084967050393904982318512462591333344760 : Int) * 13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232 - (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625 : Int) * 31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283) * (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) = (-102602829882580002757412025115756163880101781141513749044321534596954439980985560958027791886067866201796933275500408128127419416076625438006525323205 : Int) * 31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 * 13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) = N3.frac (-102602829882580002757412025115756163880101781141513749044321534596954439980985560958027791886067866201796933275500408128127419416076625438006525323205) (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-102602829882580002757412025115756163880101781141513749044321534596954439980985560958027791886067866201796933275500408128127419416076625438006525323205 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864) * (509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 : Int) = (657139707559494971968480707208118838603498930440412313060170407110665849881960314946718042621585306622073968723790302365314973101639454793566561763619768445444115063 : Int) * 1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) + ((q11EdgeS000G016082P02LogK : Rat) * L2.lo)) = N3.frac (657139707559494971968480707208118838603498930440412313060170407110665849881960314946718042621585306622073968723790302365314973101639454793566561763619768445444115063) (509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2989701232002665416241619198978429076505884184040593002642006059096010036568579146182776084967050393904982318512462591333344760 : Int) * 13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232 + (199276854822270201574932914531474245311540025129688458030527128985875556961998785598373180122142760015955039279872589511783447265625 : Int) * 31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283) * (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) = (-102602829882579972068776382486145121340432943294479971067157664624931903279807697133192019738254884052327194465515365671051370315697840623355646416955 : Int) * 31123419762022632233228834385507874881072808043596543364710371046712141276975210258147118147422754544975138238660210674782682283 * 13871650360105841802685949689938702819239842359614298247686246585211472486917001197267596160649995080034771593768560428619767389248063975415697375232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) = N3.frac (-102602829882579972068776382486145121340432943294479971067157664624931903279807697133192019738254884052327194465515365671051370315697840623355646416955) (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998807283256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-102602829882579972068776382486145121340432943294479971067157664624931903279807697133192019738254884052327194465515365671051370315697840623355646416955 : Int) * 998807283256 + (1 : Int) * 1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864) * (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) = (-102602829881510579508635844020116695035073290662762630267620601457171288526546465652306098091363159332328563765860137032106373134060546924854497482811 : Int) * 1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 * 998807283256 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) + ((q11EdgeS000G016082P02LogUp - q11EdgeS000G016082P02LogDown) / q11EdgeS000G016082P02LogDown)) = N3.frac (-102602829881510579508635844020116695035073290662762630267620601457171288526546465652306098091363159332328563765860137032106373134060546924854497482811) (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-102602829881510579508635844020116695035073290662762630267620601457171288526546465652306098091363159332328563765860137032106373134060546924854497482811 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864) * (509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 : Int) = (657139707560004912712362130801208785580466802454935666165173701513343268297307784886829327143494030955764411437709164869485582150223647460173213078516448253209130377 : Int) * 1068117077728149818806818126125280117081467861690300965071840987061283381492609092189604904370049621162677412720179153003722088972100926107008697892864 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) + ((q11EdgeS000G016082P02LogUp - q11EdgeS000G016082P02LogDown) / q11EdgeS000G016082P02LogDown)) + ((q11EdgeS000G016082P02LogK : Rat) * L2.hi)) = N3.frac (657139707560004912712362130801208785580466802454935666165173701513343268297307784886829327143494030955764411437709164869485582150223647460173213078516448253209130377) (509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418628193807 : Int) * 509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 ≤ (657139707559494971968480707208118838603498930440412313060170407110665849881960314946718042621585306622073968723790302365314973101639454793566561763619768445444115063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427488992154238047330923984967657041456090226556474590798028501531308209990350253030254608234409910400218475743997151602267066899445675553967117382460004158970789888 rfl
  have hInt115 : (657139707559494971968480707208118838603498930440412313060170407110665849881960314946718042621585306622073968723790302365314973101639454793566561763619768445444115063 : Int) * 1099511627776 < ((1418628193807 : Int)+1) * 509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81828919817879290280664553261942013396141686862438756957327804097126629970038451360082813359279827474135606706954974425661327881715120662524914617539995841029210111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) + ((q11EdgeS000G016082P02LogK : Rat) * L2.lo))) = N3.frac (1418628193807) 1099511627776 := root129_rdn_cert (1418628193807 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418628193809 : Int)-1) * 509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 < (657139707560004912712362130801208785580466802454935666165173701513343268297307784886829327143494030955764411437709164869485582150223647460173213078516448253209130377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478856857556489076885833712965533326147266598385357321573070130399008504524949227910052613272359838200871997244002969400459019161766144887974258076042756560678551551 rfl
  have hInt119 : (657139707560004912712362130801208785580466802454935666165173701513343268297307784886829327143494030955764411437709164869485582150223647460173213078516448253209130377 : Int) * 1099511627776 ≤ (1418628193809 : Int) * 509317911972117337611588538229599054852231913418913347755356305628434839960388704390337421593689737874354082450952126027928394781160796216492032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30461054415628260725754825264065728704965315033556026182286175229426335435439476480284808321329899673482085206949156627469375619394651328517773923957243439321448448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) + ((q11EdgeS000G016082P02LogUp - q11EdgeS000G016082P02LogDown) / q11EdgeS000G016082P02LogDown)) + ((q11EdgeS000G016082P02LogK : Rat) * L2.hi))) = N3.frac (1418628193809) 1099511627776 := root129_rup_cert (1418628193809 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082P02LogPositive.lo = N3.frac (1418628193807) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G016082P02LogPositive.hi = N3.frac (1418628193809) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418628193807 : Int) * 1099511627776 = (1418628193807 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) + ((q11EdgeS000G016082P02LogK : Rat) * L2.lo))) = q11EdgeS000G016082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418628193809 : Int) * 1099511627776 = (1418628193809 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082P02LogY * q11EdgeS000G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P02LogY) * q11EdgeS000G016082P02LogP6) / ((1 : Rat) - (q11EdgeS000G016082P02LogY ^ 2))))) + ((q11EdgeS000G016082P02LogUp - q11EdgeS000G016082P02LogDown) / q11EdgeS000G016082P02LogDown)) + ((q11EdgeS000G016082P02LogK : Rat) * L2.hi))) = q11EdgeS000G016082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082P02LogValue : QI := ⟨((1418628193807 : Rat) / 1099511627776), ((1418628193809 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P02LogValue_exact : logI q11EdgeS000G016082P02LogArgument = q11EdgeS000G016082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P02LogArgument q11EdgeS000G016082P02LogK q11EdgeS000G016082P02LogPositive q11EdgeS000G016082P02LogValue q11EdgeS000G016082P02LogK_exact q11EdgeS000G016082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P02LogArgument = N3.frac (90870096421714804175887228448301134201244521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (90870096421714804175887228448301134201244521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90870096421714804175887228448301134201244520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P02LogPositive.lo = N3.frac (1418628193807) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082P02LogPositive.hi = N3.frac (1418628193809) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G016082P02LogValue.lo = N3.frac (1418628193807) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082P02LogValue.hi = N3.frac (1418628193809) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418628193807 : Int) * 1099511627776 = (1418628193807 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082P02LogPositive.lo = q11EdgeS000G016082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418628193809 : Int) * 1099511627776 = (1418628193809 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G016082P02LogPositive.hi = q11EdgeS000G016082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P02AtanMagnitude : Rat := ((9531479271834744756461 : Rat) / 144911394650000000000)
def q11EdgeS000G016082P02AtanReduced : Rat := ((144911394650000000000 : Rat) / 9531479271834744756461)
def q11EdgeS000G016082P02AtanRatio : Rat := ((144911394650000000000 : Rat) / 9531479271834744756461)
def q11EdgeS000G016082P02AtanDown : Rat := ((16716373069 : Rat) / 1099511627776)
def q11EdgeS000G016082P02AtanUp : Rat := ((8358186535 : Rat) / 549755813888)
def q11EdgeS000G016082P02AtanIndex : Nat := 0
theorem q11EdgeS000G016082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P02AtanArgument = q11EdgeS000G016082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P02AtanArgument = N3.frac (9531479271834744756461) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (9531479271834744756461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531479271834744756461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P02AtanMagnitude = N3.frac (9531479271834744756461) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531479271834744756461 : Int) * 144911394650000000000 = (9531479271834744756461 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082P02AtanArgument = q11EdgeS000G016082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P02AtanMagnitude = q11EdgeS000G016082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P02AtanMagnitude = N3.frac (9531479271834744756461) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (9531479271834744756461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9386567877184744756460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (9531479271834744756461 : Int) = (144911394650000000000 : Int) * 1 * (9531479271834744756461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P02AtanMagnitude) = N3.frac (144911394650000000000) (9531479271834744756461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P02AtanReduced = N3.frac (144911394650000000000) (9531479271834744756461) := rfl
  have hInt14 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 9531479271834744756461 = (144911394650000000000 : Int) * 9531479271834744756461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P02AtanMagnitude) = q11EdgeS000G016082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P02AtanIndex_exact : atIdx q11EdgeS000G016082P02AtanReduced = q11EdgeS000G016082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P02AtanReduced = N3.frac (144911394650000000000) (9531479271834744756461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531479271834744756461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531479271834744756460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 9531479271834744756461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8372188114634744756460 rfl
  have hBridge13 : q11EdgeS000G016082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P02AtanIndex]
theorem q11EdgeS000G016082P02AtanRatio_exact : (q11EdgeS000G016082P02AtanReduced - (q11EdgeS000G016082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P02AtanReduced * ((q11EdgeS000G016082P02AtanIndex : Rat) / 4)) = q11EdgeS000G016082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P02AtanReduced = N3.frac (144911394650000000000) (9531479271834744756461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 9531479271834744756461) * (9531479271834744756461 : Int) = (144911394650000000000 : Int) * 9531479271834744756461 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P02AtanReduced - ((q11EdgeS000G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (9531479271834744756461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531479271834744756461 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P02AtanReduced * ((q11EdgeS000G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P02AtanReduced * ((q11EdgeS000G016082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (9531479271834744756461 : Int) = (144911394650000000000 : Int) * 9531479271834744756461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P02AtanReduced - ((q11EdgeS000G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P02AtanReduced * ((q11EdgeS000G016082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (9531479271834744756461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P02AtanRatio = N3.frac (144911394650000000000) (9531479271834744756461) := rfl
  have hInt35 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531479271834744756461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 9531479271834744756461 = (144911394650000000000 : Int) * 9531479271834744756461 := rfl
  have hBridge38 : ((q11EdgeS000G016082P02AtanReduced - ((q11EdgeS000G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P02AtanReduced * ((q11EdgeS000G016082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P02AtanDown_exact : rdn q11EdgeS000G016082P02AtanRatio = q11EdgeS000G016082P02AtanDown := by
  have hBridge1 : q11EdgeS000G016082P02AtanRatio = N3.frac (144911394650000000000) (9531479271834744756461) := rfl
  have hInt2 : 0 < (9531479271834744756461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16716373069 : Int) * 9531479271834744756461 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7481780333006375851191 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((16716373069 : Int)+1) * 9531479271834744756461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2049698938828368905269 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P02AtanRatio) = N3.frac (16716373069) 1099511627776 := root129_rdn_cert (16716373069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16716373069 : Int) * 1099511627776 = (16716373069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P02AtanRatio) = q11EdgeS000G016082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P02AtanUp_exact : rup q11EdgeS000G016082P02AtanRatio = q11EdgeS000G016082P02AtanUp := by
  have hBridge1 : q11EdgeS000G016082P02AtanRatio = N3.frac (144911394650000000000) (9531479271834744756461) := rfl
  have hInt2 : 0 < (9531479271834744756461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16716373070 : Int)-1) * 9531479271834744756461 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7481780333006375851190 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (16716373070 : Int) * 9531479271834744756461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2049698938828368905270 rfl
  have hBridge5 : (rup q11EdgeS000G016082P02AtanRatio) = N3.frac (16716373070) 1099511627776 := root129_rup_cert (16716373070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P02AtanUp = N3.frac (8358186535) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16716373070 : Int) * 549755813888 = (8358186535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P02AtanRatio) = q11EdgeS000G016082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P02AtanH0 : Rat := ((813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G016082P02AtanH1 : Rat := ((224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G016082P02AtanH2 : Rat := ((111292990482439104512623369453105394914288161303685657686259730599212846263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G016082P02AtanH3 : Rat := ((13151150451874928300261128785969324689945445826925 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G016082P02AtanH4 : Rat := ((1208697189236698456859917 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G016082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P02AtanP1 : Rat := ((279437128581988478761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082P02AtanP2 : Rat := ((78085108830146762406836266226542948095121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082P02AtanP3 : Rat := ((21819878596508284807408936390112500352344615214399653516225081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082P02AtanP4 : Rat := ((6097284221015863885919946707784979447076756263488062531027388248000687522464004641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082P02AtanP5 : Rat := ((1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082P02AtanP6 : Rat := ((476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082P02AtanH6_exact : hsum (-q11EdgeS000G016082P02AtanDown ^ 2) 6 0 = q11EdgeS000G016082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge8 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (-279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P02AtanH5_exact : hsum (-q11EdgeS000G016082P02AtanDown ^ 2) 5 1 = q11EdgeS000G016082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge8 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (-279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-279437128581988478761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH6)) = q11EdgeS000G016082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P02AtanDown ^ 2) 5 0 q11EdgeS000G016082P02AtanH6 q11EdgeS000G016082P02AtanH5 q11EdgeS000G016082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_05d0baca55d1b476 : q11EdgeS000G016082P02AtanH4 = N3.frac (1208697189236698456859917) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanH4_exact : hsum (-q11EdgeS000G016082P02AtanDown ^ 2) 4 2 = q11EdgeS000G016082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge8 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (-279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P02AtanH4 = N3.frac (1208697189236698456859917) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05d0baca55d1b476
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-279437128581988478761 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-25403375325635316251 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH5) = N3.frac (-25403375325635316251) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-25403375325635316251 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208697189236698456859917 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH5)) = N3.frac (1208697189236698456859917) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208697189236698456859917 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208697189236698456859917 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH5)) = q11EdgeS000G016082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P02AtanDown ^ 2) 4 1 q11EdgeS000G016082P02AtanH5 q11EdgeS000G016082P02AtanH4 q11EdgeS000G016082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b6c5207d6fba6faa : q11EdgeS000G016082P02AtanH3 = N3.frac (13151150451874928300261128785969324689945445826925) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanH3_exact : hsum (-q11EdgeS000G016082P02AtanDown ^ 2) 3 3 = q11EdgeS000G016082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge8 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (-279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P02AtanH3 = N3.frac (13151150451874928300261128785969324689945445826925) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6c5207d6fba6faa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P02AtanH4 = N3.frac (1208697189236698456859917) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05d0baca55d1b476
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-279437128581988478761 : Int) * (1208697189236698456859917 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-337754871885423367433529782460355279706722837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH4) = N3.frac (-337754871885423367433529782460355279706722837) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-337754871885423367433529782460355279706722837 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13151150451874928300261128785969324689945445826925 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH4)) = N3.frac (13151150451874928300261128785969324689945445826925) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13151150451874928300261128785969324689945445826925 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13151150451874928300261128785969324689945445826925 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH4)) = q11EdgeS000G016082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P02AtanDown ^ 2) 3 2 q11EdgeS000G016082P02AtanH4 q11EdgeS000G016082P02AtanH3 q11EdgeS000G016082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ea0f88d1df14b9d2 : q11EdgeS000G016082P02AtanH2 = N3.frac (111292990482439104512623369453105394914288161303685657686259730599212846263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanH2_exact : hsum (-q11EdgeS000G016082P02AtanDown ^ 2) 2 4 = q11EdgeS000G016082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge8 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (-279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P02AtanH2 = N3.frac (111292990482439104512623369453105394914288161303685657686259730599212846263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea0f88d1df14b9d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P02AtanH3 = N3.frac (13151150451874928300261128785969324689945445826925) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b6c5207d6fba6faa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-279437128581988478761 : Int) * (13151150451874928300261128785969324689945445826925 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-3674919719821650224874618739694316568664839895667335080292016444439925 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH3) = N3.frac (-3674919719821650224874618739694316568664839895667335080292016444439925) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-3674919719821650224874618739694316568664839895667335080292016444439925 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111292990482439104512623369453105394914288161303685657686259730599212846263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH3)) = N3.frac (111292990482439104512623369453105394914288161303685657686259730599212846263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111292990482439104512623369453105394914288161303685657686259730599212846263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111292990482439104512623369453105394914288161303685657686259730599212846263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH3)) = q11EdgeS000G016082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P02AtanDown ^ 2) 2 3 q11EdgeS000G016082P02AtanH3 q11EdgeS000G016082P02AtanH2 q11EdgeS000G016082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_595cbc4eb8e85759 : q11EdgeS000G016082P02AtanH1 = N3.frac (224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanH1_exact : hsum (-q11EdgeS000G016082P02AtanDown ^ 2) 1 5 = q11EdgeS000G016082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge8 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (-279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P02AtanH1 = N3.frac (224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_595cbc4eb8e85759
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P02AtanH2 = N3.frac (111292990482439104512623369453105394914288161303685657686259730599212846263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea0f88d1df14b9d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-279437128581988478761 : Int) * (111292990482439104512623369453105394914288161303685657686259730599212846263 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-31099393691715356027536500025779467345505375272671368978963346640057844443807820044652333720143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH2) = N3.frac (-31099393691715356027536500025779467345505375272671368978963346640057844443807820044652333720143) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-31099393691715356027536500025779467345505375272671368978963346640057844443807820044652333720143 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH2)) = N3.frac (224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH2)) = q11EdgeS000G016082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P02AtanDown ^ 2) 1 4 q11EdgeS000G016082P02AtanH2 q11EdgeS000G016082P02AtanH1 q11EdgeS000G016082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03ab86d3cf7c577b : q11EdgeS000G016082P02AtanH0 = N3.frac (813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanH0_exact : hsum (-q11EdgeS000G016082P02AtanDown ^ 2) 0 6 = q11EdgeS000G016082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge8 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (-279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P02AtanH0 = N3.frac (813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03ab86d3cf7c577b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P02AtanH1 = N3.frac (224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_595cbc4eb8e85759
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-279437128581988478761 : Int) * (224247539378003843295449742647777192565938469472175869475460405474693013362523449932366366794620337 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-62663088495365784651944432458164199071437589073542388909565795076239388737993998612082319815210722969393769649183162457 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH1) = N3.frac (-62663088495365784651944432458164199071437589073542388909565795076239388737993998612082319815210722969393769649183162457) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-62663088495365784651944432458164199071437589073542388909565795076239388737993998612082319815210722969393769649183162457 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH1)) = N3.frac (813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P02AtanDown ^ 2)) * q11EdgeS000G016082P02AtanH1)) = q11EdgeS000G016082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P02AtanDown ^ 2) 0 5 q11EdgeS000G016082P02AtanH1 q11EdgeS000G016082P02AtanH0 q11EdgeS000G016082P02AtanH1_exact hBridge33
theorem q11EdgeS000G016082P02AtanP0_exact : (q11EdgeS000G016082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a5f98cdc2db81a70 : q11EdgeS000G016082P02AtanP1 = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanP1_exact : (q11EdgeS000G016082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P02AtanP1 = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a5f98cdc2db81a70
  have hBridge2 : q11EdgeS000G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge10 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (279437128581988478761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P02AtanP0 * (q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279437128581988478761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (279437128581988478761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P02AtanP0 * (q11EdgeS000G016082P02AtanDown ^ 2)) = q11EdgeS000G016082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02AtanDown ^ 2) 0 q11EdgeS000G016082P02AtanP0 q11EdgeS000G016082P02AtanP1 q11EdgeS000G016082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11db0d87da3a3641 : q11EdgeS000G016082P02AtanP2 = N3.frac (78085108830146762406836266226542948095121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanP2_exact : (q11EdgeS000G016082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P02AtanP2 = N3.frac (78085108830146762406836266226542948095121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11db0d87da3a3641
  have hBridge2 : q11EdgeS000G016082P02AtanP1 = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a5f98cdc2db81a70
  have hBridge3 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge10 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279437128581988478761 : Int) * (279437128581988478761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (78085108830146762406836266226542948095121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P02AtanP1 * (q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (78085108830146762406836266226542948095121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78085108830146762406836266226542948095121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (78085108830146762406836266226542948095121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P02AtanP1 * (q11EdgeS000G016082P02AtanDown ^ 2)) = q11EdgeS000G016082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02AtanDown ^ 2) 1 q11EdgeS000G016082P02AtanP1 q11EdgeS000G016082P02AtanP2 q11EdgeS000G016082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e9c9120ead2a27e : q11EdgeS000G016082P02AtanP3 = N3.frac (21819878596508284807408936390112500352344615214399653516225081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanP3_exact : (q11EdgeS000G016082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P02AtanP3 = N3.frac (21819878596508284807408936390112500352344615214399653516225081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e9c9120ead2a27e
  have hBridge2 : q11EdgeS000G016082P02AtanP2 = N3.frac (78085108830146762406836266226542948095121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11db0d87da3a3641
  have hBridge3 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge10 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78085108830146762406836266226542948095121 : Int) * (279437128581988478761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21819878596508284807408936390112500352344615214399653516225081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P02AtanP2 * (q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (21819878596508284807408936390112500352344615214399653516225081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21819878596508284807408936390112500352344615214399653516225081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21819878596508284807408936390112500352344615214399653516225081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P02AtanP2 * (q11EdgeS000G016082P02AtanDown ^ 2)) = q11EdgeS000G016082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02AtanDown ^ 2) 2 q11EdgeS000G016082P02AtanP2 q11EdgeS000G016082P02AtanP3 q11EdgeS000G016082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b422271a271ea1d9 : q11EdgeS000G016082P02AtanP4 = N3.frac (6097284221015863885919946707784979447076756263488062531027388248000687522464004641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanP4_exact : (q11EdgeS000G016082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P02AtanP4 = N3.frac (6097284221015863885919946707784979447076756263488062531027388248000687522464004641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b422271a271ea1d9
  have hBridge2 : q11EdgeS000G016082P02AtanP3 = N3.frac (21819878596508284807408936390112500352344615214399653516225081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e9c9120ead2a27e
  have hBridge3 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge10 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21819878596508284807408936390112500352344615214399653516225081 : Int) * (279437128581988478761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6097284221015863885919946707784979447076756263488062531027388248000687522464004641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P02AtanP3 * (q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (6097284221015863885919946707784979447076756263488062531027388248000687522464004641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6097284221015863885919946707784979447076756263488062531027388248000687522464004641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6097284221015863885919946707784979447076756263488062531027388248000687522464004641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P02AtanP3 * (q11EdgeS000G016082P02AtanDown ^ 2)) = q11EdgeS000G016082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02AtanDown ^ 2) 3 q11EdgeS000G016082P02AtanP3 q11EdgeS000G016082P02AtanP4 q11EdgeS000G016082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_66c20e396a2e6ec2 : q11EdgeS000G016082P02AtanP5 = N3.frac (1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanP5_exact : (q11EdgeS000G016082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P02AtanP5 = N3.frac (1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66c20e396a2e6ec2
  have hBridge2 : q11EdgeS000G016082P02AtanP4 = N3.frac (6097284221015863885919946707784979447076756263488062531027388248000687522464004641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b422271a271ea1d9
  have hBridge3 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge10 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6097284221015863885919946707784979447076756263488062531027388248000687522464004641 : Int) * (279437128581988478761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P02AtanP4 * (q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P02AtanP4 * (q11EdgeS000G016082P02AtanDown ^ 2)) = q11EdgeS000G016082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02AtanDown ^ 2) 4 q11EdgeS000G016082P02AtanP4 q11EdgeS000G016082P02AtanP5 q11EdgeS000G016082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b3501f3a097c76f : q11EdgeS000G016082P02AtanP6 = N3.frac (476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanP6_exact : (q11EdgeS000G016082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P02AtanP6 = N3.frac (476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1b3501f3a097c76f
  have hBridge2 : q11EdgeS000G016082P02AtanP5 = N3.frac (1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66c20e396a2e6ec2
  have hBridge3 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16716373069 : Int) * (16716373069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279437128581988478761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P02AtanDown ^ 2) = (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanDown) := pow_two q11EdgeS000G016082P02AtanDown
  have hBridge10 : (q11EdgeS000G016082P02AtanDown ^ 2) = N3.frac (279437128581988478761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1703807594868939415082861074951277729720127150114967742144500261478136912183626071140651123395633929801 : Int) * (279437128581988478761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P02AtanP5 * (q11EdgeS000G016082P02AtanDown ^ 2)) = N3.frac (476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P02AtanP5 * (q11EdgeS000G016082P02AtanDown ^ 2)) = q11EdgeS000G016082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P02AtanDown ^ 2) 5 q11EdgeS000G016082P02AtanP5 q11EdgeS000G016082P02AtanP6 q11EdgeS000G016082P02AtanP5_exact hBridge19
def q11EdgeS000G016082P02AtanSeries : QI := ⟨((213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Rat) / (4095 * 2 ^ 520)), ((213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G016082P02AtanShifted : QI := ⟨((213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Rat) / (4095 * 2 ^ 520)), ((213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G016082P02AtanPositive : QI := ⟨((417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437 : Rat) / (78105926513671875 * 2 ^ 520)), ((417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G016082P02AtanValue : QI := ⟨((855196870449 : Rat) / 549755813888), ((427598435225 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_223d13ae84838f45 : q11EdgeS000G016082P02AtanSeries.lo = N3.frac (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a2441cbe436480d : q11EdgeS000G016082P02AtanSeries.hi = N3.frac (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanSeries_exact : atser q11EdgeS000G016082P02AtanRatio = q11EdgeS000G016082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P02AtanRatio q11EdgeS000G016082P02AtanDown q11EdgeS000G016082P02AtanUp q11EdgeS000G016082P02AtanH0 q11EdgeS000G016082P02AtanP6 q11EdgeS000G016082P02AtanSeries
    q11EdgeS000G016082P02AtanDown_exact q11EdgeS000G016082P02AtanUp_exact q11EdgeS000G016082P02AtanH0_exact q11EdgeS000G016082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P02AtanDown = N3.frac (16716373069) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P02AtanUp = N3.frac (8358186535) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082P02AtanH0 = N3.frac (813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03ab86d3cf7c577b
  have hBridge7 : q11EdgeS000G016082P02AtanP6 = N3.frac (476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1b3501f3a097c76f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16716373069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16716373069 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (16716373069 : Int) * (813346048508880839956962594748490576214785887152131864152748131515227761546566982309726203963428206179340105401766277250983 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (13596195981071423280386668637894028696637138763591170199859765368001223516518186092486906532697852326691300322129707222070719574976827 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanH0) = N3.frac (13596195981071423280386668637894028696637138763591170199859765368001223516518186092486906532697852326691300322129707222070719574976827) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16716373069 : Int) * (476107101966360356795966820160925244497747902735985974056408076569964228551608308727697617807656264454995739082120253456561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7958783937270103212293330880355657003244393472447067353878272658048239924453466008652322112695360001144632735302105784300710461755709 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanP6) = N3.frac (7958783937270103212293330880355657003244393472447067353878272658048239924453466008652322112695360001144632735302105784300710461755709) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7958783937270103212293330880355657003244393472447067353878272658048239924453466008652322112695360001144632735302105784300710461755709 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7958783937270103212293330880355657003244393472447067353878272658048239924453466008652322112695360001144632735302105784300710461755709 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanP6) / (13 : Rat)) = N3.frac (7958783937270103212293330880355657003244393472447067353878272658048239924453466008652322112695360001144632735302105784300710461755709) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((13596195981071423280386668637894028696637138763591170199859765368001223516518186092486906532697852326691300322129707222070719574976827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7958783937270103212293330880355657003244393472447067353878272658048239924453466008652322112695360001144632735302105784300710461755709 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanH0) - ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanP6) / (13 : Rat))) = N3.frac (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((13596195981071423280386668637894028696637138763591170199859765368001223516518186092486906532697852326691300322129707222070719574976827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7958783937270103212293330880355657003244393472447067353878272658048239924453466008652322112695360001144632735302105784300710461755709 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (213678300810752668822446692920107515462923119133849500830652263031469871994750357832178688340268221239134233680753538948328064926152700393960583015281992234511 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanH0) + ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanP6) / (13 : Rat))) = N3.frac (213678300810752668822446692920107515462923119133849500830652263031469871994750357832178688340268221239134233680753538948328064926152700393960583015281992234511) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8358186535 : Int) * 1099511627776 - (16716373069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082P02AtanUp - q11EdgeS000G016082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((213678300810752668822446692920107515462923119133849500830652263031469871994750357832178688340268221239134233680753538948328064926152700393960583015281992234511 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanH0) + ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P02AtanUp - q11EdgeS000G016082P02AtanDown)) = N3.frac (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P02AtanSeries.lo = N3.frac (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_223d13ae84838f45
  have hBridge52 : q11EdgeS000G016082P02AtanSeries.hi = N3.frac (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a2441cbe436480d
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanH0) - ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanP6) / (13 : Rat))) = q11EdgeS000G016082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanH0) + ((q11EdgeS000G016082P02AtanDown * q11EdgeS000G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P02AtanUp - q11EdgeS000G016082P02AtanDown)) = q11EdgeS000G016082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_125a1f7c0aa77112 : q11EdgeS000G016082P02AtanShifted.lo = N3.frac (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_912555ed1e119290 : q11EdgeS000G016082P02AtanShifted.hi = N3.frac (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanShifted_exact : atanS q11EdgeS000G016082P02AtanReduced = q11EdgeS000G016082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P02AtanReduced q11EdgeS000G016082P02AtanRatio q11EdgeS000G016082P02AtanIndex q11EdgeS000G016082P02AtanSeries q11EdgeS000G016082P02AtanShifted
    q11EdgeS000G016082P02AtanIndex_exact q11EdgeS000G016082P02AtanRatio_exact q11EdgeS000G016082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P02AtanSeries.lo = N3.frac (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_223d13ae84838f45
  have hBridge5 : q11EdgeS000G016082P02AtanSeries.hi = N3.frac (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a2441cbe436480d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P02AtanSeries.lo) = N3.frac (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P02AtanSeries.hi) = N3.frac (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P02AtanShifted.lo = N3.frac (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_125a1f7c0aa77112
  have hBridge17 : q11EdgeS000G016082P02AtanShifted.hi = N3.frac (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_912555ed1e119290
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P02AtanSeries.lo) = q11EdgeS000G016082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P02AtanSeries.hi) = q11EdgeS000G016082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1fb14de6443854e5 : q11EdgeS000G016082P02AtanPositive.lo = N3.frac (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19baba1dcafb80be : q11EdgeS000G016082P02AtanPositive.hi = N3.frac (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P02AtanPositive_exact : atanP q11EdgeS000G016082P02AtanMagnitude = q11EdgeS000G016082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P02AtanMagnitude q11EdgeS000G016082P02AtanReduced q11EdgeS000G016082P02AtanShifted q11EdgeS000G016082P02AtanPositive
    q11EdgeS000G016082P02AtanReduced_exact q11EdgeS000G016082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P02AtanMagnitude = N3.frac (9531479271834744756461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (9531479271834744756461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9386567877184744756460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P02AtanShifted.lo = N3.frac (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_125a1f7c0aa77112
  have hBridge24 : q11EdgeS000G016082P02AtanShifted.hi = N3.frac (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_912555ed1e119290
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (213678300823536229135990681107615156118926135155890010224865319894238119744416255102645628554660874731179233302653030231270225046909559854367268543611250505231 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P02AtanShifted.hi) = N3.frac (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (213678300810752668822441678886227035297899374335394876766740219063582230342317414520404117949115815555548782717822540871527343807529460067316473567691086137841 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P02AtanShifted.lo) = N3.frac (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P02AtanPositive.lo = N3.frac (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fb14de6443854e5
  have hBridge46 : q11EdgeS000G016082P02AtanPositive.hi = N3.frac (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19baba1dcafb80be
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P02AtanShifted.hi) = q11EdgeS000G016082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P02AtanShifted.lo) = q11EdgeS000G016082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P02AtanValue_exact : atanI q11EdgeS000G016082P02AtanArgument = q11EdgeS000G016082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P02AtanArgument q11EdgeS000G016082P02AtanMagnitude q11EdgeS000G016082P02AtanPositive q11EdgeS000G016082P02AtanValue
    q11EdgeS000G016082P02AtanMagnitude_exact q11EdgeS000G016082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P02AtanArgument = N3.frac (9531479271834744756461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (9531479271834744756461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531479271834744756461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P02AtanPositive.lo = N3.frac (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fb14de6443854e5
  have hBridge10 : q11EdgeS000G016082P02AtanPositive.hi = N3.frac (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19baba1dcafb80be
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1710393740898 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206306898527635738744356752528187414313020066448273616061835582184781209359927128610934974139494361189639632690864952159148505674088284682378185010124484043646613522703450112 rfl
  have hInt13 : (417040282186270699532140312241887376623022221541491505208733079894489015637268063622783511747971103274054032808903893090506523518619598489827160391517565781236904199653187437 : Int) * 1099511627776 < ((1710393740898 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61783792259058280409723483641992956253522917122653390196845980862292148565615717434004846421997189281017986739182217656506387637019729008689421399445410356353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P02AtanPositive.lo) = N3.frac (1710393740898) 1099511627776 := root129_rdn_cert (1710393740898 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1710393740900 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206306900001585049748513054927318593946634841062799100330978505855419254269311758488374899297438046535400962280766901436319607891474786804499756612680512016898041201645584383 rfl
  have hInt17 : (417040282186514526596346003927887728295731762294876875396872441175233052855948915754544175904800528380278763394118548592183520745854446227543946419961231543345158186290880659 : Int) * 1099511627776 ≤ (1710393740900 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61783790785108969405567181242861776619908142508127905927703057191654103656231087556564921264053503935256657149280268379335285419633226886567849796889382383101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G016082P02AtanPositive.hi) = N3.frac (1710393740900) 1099511627776 := root129_rup_cert (1710393740900 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P02AtanValue.lo = N3.frac (855196870449) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G016082P02AtanValue.hi = N3.frac (427598435225) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710393740898 : Int) * 549755813888 = (855196870449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P02AtanPositive.lo) = q11EdgeS000G016082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710393740900 : Int) * 274877906944 = (427598435225 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P02AtanPositive.hi) = q11EdgeS000G016082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P02 : EV := ⟨⟨((-694149641751 : Rat) / 1099511627776), ((-694149641749 : Rat) / 1099511627776)⟩, ⟨((1418628193807 : Rat) / 2199023255552), ((1418628193809 : Rat) / 2199023255552)⟩, ⟨((855196870449 : Rat) / 549755813888), ((427598435225 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G016082P02AtU_exact : edge q11EdgeS000G016082P02U q11EdgeS000G016082Y = q11EdgeS000G016082P02 := by
  refine q11Edge082_exact q11EdgeS000G016082P02U q11EdgeS000G016082Y q11EdgeS000G016082P02LogArgument q11EdgeS000G016082P02AtanArgument q11EdgeS000G016082P02LogValue q11EdgeS000G016082P02AtanValue q11EdgeS000G016082P02
    q11EdgeS000G016082P02LogArgument_exact q11EdgeS000G016082P02AtanArgument_exact q11EdgeS000G016082P02LogValue_exact q11EdgeS000G016082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P02U = N3.frac (9531479271834744756461) (5000800873831521445000) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (5000800873831521445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000800873831521444999 rfl
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (9531479271834744756461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531479271834744756461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P02LogValue.lo = N3.frac (1418628193807) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082P02LogValue.hi = N3.frac (1418628193809) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418628193807 : Int) * (2199023255552 : Int) = (1418628193807 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.lo) = N3.frac (1418628193807) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418628193809 : Int) * (2199023255552 : Int) = (1418628193809 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.hi) = N3.frac (1418628193809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P02AtanValue.lo = N3.frac (855196870449) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G016082P02AtanValue.hi = N3.frac (427598435225) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418628193807 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780395061745 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780395061745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199375483588055738388240662528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531479271834744756461 : Int) * (-780395061745 : Int) * (2199375483588055738388240662528000 : Int) = (-1487663870972932654730939416536889 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1487663870972932654730939416536889) (2199375483588055738388240662528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (855196870449 : Int) * (4295655241382921364039532544 : Int) = (193637142495437440152890625 : Int) * 1000160174766304289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P02AtanValue.lo) = N3.frac (193637142495437440152890625) (4295655241382921364039532544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199375483588055738388240662528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199375483588055738388240662528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1487663870972932654730939416536889 : Int) * 4295655241382921364039532544 + (193637142495437440152890625 : Int) * 2199375483588055738388240662528000) * (2199375483588055738388240662528000 : Int) = (-1388521654015268685372659416536889 : Int) * 2199375483588055738388240662528000 * 4295655241382921364039532544 := rfl
  have hBridge57 : ((q11EdgeS000G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P02AtanValue.lo)) = N3.frac (-1388521654015268685372659416536889) (2199375483588055738388240662528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418628193809 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780395061743 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780395061743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531479271834744756461 : Int) * (-780395061743 : Int) * (10996877417940278691941203312640000 : Int) = (-7438319354845600315111027593171523 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7438319354845600315111027593171523) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (427598435225 : Int) * (2147827620691460682019766272 : Int) = (96818571247831932103515625 : Int) * 1000160174766304289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P02AtanValue.hi) = N3.frac (96818571247831932103515625) (2147827620691460682019766272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147827620691460682019766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7438319354845600315111027593171523 : Int) * 2147827620691460682019766272 + (96818571247831932103515625 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (-6942608270056700822741027593171523 : Int) * 10996877417940278691941203312640000 * 2147827620691460682019766272 := rfl
  have hBridge77 : ((q11EdgeS000G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P02AtanValue.hi)) = N3.frac (-6942608270056700822741027593171523) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199375483588055738388240662528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-694149641751 : Int) * 2199375483588055738388240662528000 ≤ (-1388521654015268685372659416536889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29312252724677802452852865499136 rfl
  have hInt80 : (-1388521654015268685372659416536889 : Int) * 1099511627776 < ((-694149641751 : Int)+1) * 2199375483588055738388240662528000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170063230863377935935387797028863 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P02AtanValue.lo))) = N3.frac (-694149641751) 1099511627776 := root129_rdn_cert (-694149641751 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-694149641749 : Int)-1) * 10996877417940278691941203312640000 < (-6942608270056700822741027593171523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10746955477919204466016490620977151 rfl
  have hInt84 : (-6942608270056700822741027593171523 : Int) * 1099511627776 ≤ (-694149641749 : Int) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249921940021074225924712691662848 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P02AtanValue.hi))) = N3.frac (-694149641749) 1099511627776 := root129_rup_cert (-694149641749 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P02.g.lo = N3.frac (-694149641751) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-694149641751 : Int) * 1099511627776 = (-694149641751 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P02AtanValue.lo))) = q11EdgeS000G016082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P02.g.hi = N3.frac (-694149641749) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-694149641749 : Int) * 1099511627776 = (-694149641749 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P02AtanValue.hi))) = q11EdgeS000G016082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P02.l.lo = N3.frac (1418628193807) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418628193807 : Int) * 2199023255552 = (1418628193807 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.lo) = q11EdgeS000G016082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P02.l.hi = N3.frac (1418628193809) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418628193809 : Int) * 2199023255552 = (1418628193809 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P02LogValue.hi) = q11EdgeS000G016082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P02.a.lo = N3.frac (855196870449) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855196870449 : Int) * 549755813888 = (855196870449 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G016082P02AtanValue.lo = q11EdgeS000G016082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P02.a.hi = N3.frac (427598435225) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427598435225 : Int) * 274877906944 = (427598435225 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G016082P02AtanValue.hi = q11EdgeS000G016082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P02_exact : edge (q11EdgeS000G016082X - pinnedEdge 2) q11EdgeS000G016082Y = q11EdgeS000G016082P02 := by
  rw [q11EdgeS000G016082P02U_exact]
  exact q11EdgeS000G016082P02AtU_exact

end Li2Lean.P0.Q11Data
end
