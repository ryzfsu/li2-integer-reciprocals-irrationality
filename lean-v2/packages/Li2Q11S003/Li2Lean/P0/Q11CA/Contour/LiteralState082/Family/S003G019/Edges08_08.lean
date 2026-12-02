/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G019.Coordinates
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
def q11EdgeS003G019082P08U : Rat := ((1413953101856987588431 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082P08LogArgument : Rat := ((2146952176343350834926101075786781045041761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082P08AtanArgument : Rat := ((1413953101856987588431 : Rat) / 384303008175000000000)
theorem q11EdgeS003G019082P08U_exact : q11EdgeS003G019082X - pinnedEdge 8 = q11EdgeS003G019082P08U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (40 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (1413953101856987588431 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 8) = N3.frac (1413953101856987588431) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P08U = N3.frac (1413953101856987588431) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1413953101856987588431 : Int) * 1272530280062142845000 = (1413953101856987588431 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 8) = q11EdgeS003G019082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P08LogArgument_exact : q11EdgeS003G019082P08U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P08LogArgument := by
  have hBridge1 : q11EdgeS003G019082P08U = N3.frac (1413953101856987588431) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1413953101856987588431 : Int) * (1413953101856987588431 : Int) * (1619333313675035703899554933184694025000000 : Int) = (1999263374250996718095476075786781045041761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082P08U * q11EdgeS003G019082P08U) = N3.frac (1999263374250996718095476075786781045041761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08U ^ 2) = (q11EdgeS003G019082P08U * q11EdgeS003G019082P08U) := pow_two q11EdgeS003G019082P08U
  have hBridge8 : (q11EdgeS003G019082P08U ^ 2) = N3.frac (1999263374250996718095476075786781045041761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt10 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76860601635000000 : Int) * (76860601635000000 : Int) * (64773332547001428155982197327387761 : Int) = (5907552083694164673225000000000000 : Int) * 254506056012428569 * 254506056012428569 := rfl
  have hBridge14 : (q11EdgeS003G019082Y * q11EdgeS003G019082Y) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G019082Y ^ 2) = (q11EdgeS003G019082Y * q11EdgeS003G019082Y) := pow_two q11EdgeS003G019082Y
  have hBridge16 : (q11EdgeS003G019082Y ^ 2) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := hBridge15.trans hBridge14
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1999263374250996718095476075786781045041761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (2146952176343350834926101075786781045041761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P08U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P08LogArgument = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2146952176343350834926101075786781045041761 : Int) * 1619333313675035703899554933184694025000000 = (2146952176343350834926101075786781045041761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082P08U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P08AtanArgument_exact : q11EdgeS003G019082P08U / q11EdgeS003G019082Y = q11EdgeS003G019082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P08U = N3.frac (1413953101856987588431) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1413953101856987588431 : Int) * 254506056012428569 * (384303008175000000000 : Int) = (1413953101856987588431 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P08U / q11EdgeS003G019082Y) = N3.frac (1413953101856987588431) (384303008175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P08AtanArgument = N3.frac (1413953101856987588431) (384303008175000000000) := rfl
  have hInt10 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1413953101856987588431 : Int) * 384303008175000000000 = (1413953101856987588431 : Int) * 384303008175000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P08U / q11EdgeS003G019082Y) = q11EdgeS003G019082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P08LogK : Int := 0
def q11EdgeS003G019082P08LogDown : Rat := ((1457759722617 : Rat) / 1099511627776)
def q11EdgeS003G019082P08LogUp : Rat := ((728879861309 : Rat) / 549755813888)
def q11EdgeS003G019082P08LogY : Rat := ((358248094841 : Rat) / 2557271350393)
theorem q11EdgeS003G019082P08LogK_exact : logRed q11EdgeS003G019082P08LogArgument = q11EdgeS003G019082P08LogK := by
  have hBridge1 : q11EdgeS003G019082P08LogArgument = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-103362907790240101403224184293687825760159 : Int) * 2146952176343350834926101075786781045041761 + (137041100778568026675957625030493900175669 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P08LogArgument.num = (2146952176343350834926101075786781045041761 : Int) ∧ q11EdgeS003G019082P08LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-103362907790240101403224184293687825760159) (137041100778568026675957625030493900175669) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2146952176343350834926101075786781045041761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2146952176343350834926101075786781045041761 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2146952176343350834926101075786781045041761 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1619333313675035703899554933184694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1619333313675035703899554933184694025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1619333313675035703899554933184694025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2146952176343350834926101075786781045041761 : Int) * 1 * (1619333313675035703899554933184694025000000 : Int) = (2146952176343350834926101075786781045041761 : Int) * 1619333313675035703899554933184694025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P08LogArgument / pow2z (0 : Int)) = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2146952176343350834926101075786781045041761 : Int) * 3 ≤ (4 : Int) * 1619333313675035703899554933184694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36476725670090310819916505378432964874717 rfl
  have hBridge42 : (q11EdgeS003G019082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt45 : (2 : Int) * 1619333313675035703899554933184694025000000 ≤ (2146952176343350834926101075786781045041761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3202189901679981096979193360990955085125283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2146952176343350834926101075786781045041761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G019082P08LogDown_exact : rdn (q11EdgeS003G019082P08LogArgument / pow2z q11EdgeS003G019082P08LogK) = q11EdgeS003G019082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogArgument = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2146952176343350834926101075786781045041761 : Int) * 1 * (1619333313675035703899554933184694025000000 : Int) = (2146952176343350834926101075786781045041761 : Int) * 1619333313675035703899554933184694025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P08LogArgument / pow2z q11EdgeS003G019082P08LogK) = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619333313675035703899554933184694025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1457759722617 : Int) * 1619333313675035703899554933184694025000000 ≤ (2146952176343350834926101075786781045041761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1115975389659521878354836423151747582553536 rfl
  have hInt18 : (2146952176343350834926101075786781045041761 : Int) * 1099511627776 < ((1457759722617 : Int)+1) * 1619333313675035703899554933184694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503357924015513825544718510032946442446463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P08LogArgument / pow2z q11EdgeS003G019082P08LogK)) = N3.frac (1457759722617) 1099511627776 := root129_rdn_cert (1457759722617 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P08LogDown = N3.frac (1457759722617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1457759722617 : Int) * 1099511627776 = (1457759722617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P08LogArgument / pow2z q11EdgeS003G019082P08LogK)) = q11EdgeS003G019082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P08LogUp_exact : rup (q11EdgeS003G019082P08LogArgument / pow2z q11EdgeS003G019082P08LogK) = q11EdgeS003G019082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogArgument = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2146952176343350834926101075786781045041761 : Int) * 1 * (1619333313675035703899554933184694025000000 : Int) = (2146952176343350834926101075786781045041761 : Int) * 1619333313675035703899554933184694025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P08LogArgument / pow2z q11EdgeS003G019082P08LogK) = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619333313675035703899554933184694025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1457759722618 : Int)-1) * 1619333313675035703899554933184694025000000 < (2146952176343350834926101075786781045041761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1115975389659521878354836423151747582553535 rfl
  have hInt18 : (2146952176343350834926101075786781045041761 : Int) * 1099511627776 ≤ (1457759722618 : Int) * 1619333313675035703899554933184694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503357924015513825544718510032946442446464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P08LogArgument / pow2z q11EdgeS003G019082P08LogK)) = N3.frac (1457759722618) 1099511627776 := root129_rup_cert (1457759722618 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P08LogUp = N3.frac (728879861309) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1457759722618 : Int) * 549755813888 = (728879861309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P08LogArgument / pow2z q11EdgeS003G019082P08LogK)) = q11EdgeS003G019082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P08LogY_exact : logCoordinate q11EdgeS003G019082P08LogDown = q11EdgeS003G019082P08LogY := by
  have hBridge1 : q11EdgeS003G019082P08LogDown = N3.frac (1457759722617) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1457759722617 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (358248094841 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P08LogDown - (1 : Rat)) = N3.frac (358248094841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1457759722617 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2557271350393 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P08LogDown + (1 : Rat)) = N3.frac (2557271350393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358248094841 : Int) * 1099511627776 * (2557271350393 : Int) = (358248094841 : Int) * 1099511627776 * (2557271350393 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P08LogDown - (1 : Rat)) / (q11EdgeS003G019082P08LogDown + (1 : Rat))) = N3.frac (358248094841) (2557271350393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P08LogDown = ((q11EdgeS003G019082P08LogDown - (1 : Rat)) / (q11EdgeS003G019082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P08LogDown = N3.frac (358248094841) (2557271350393) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt23 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358248094841 : Int) * 2557271350393 = (358248094841 : Int) * 2557271350393 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P08LogDown = q11EdgeS003G019082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P08LogH0 : Rat := ((5959897976735890353583154034379437726565754857751500699914528274193713232577625804071749968367247887209453819443154558059635956 : Rat) / 5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255)
def q11EdgeS003G019082P08LogH1 : Rat := ((305389703897602388315330838511726193161134326571820616665601329025785923869792976043846077384980642821 : Rat) / 905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495)
def q11EdgeS003G019082P08LogH2 : Rat := ((28082440169881365268437409960436067783988233876715189586037135411435974889376 : Rat) / 138441430443599319995156711499884897502903362516432657869874028203758213020255)
def q11EdgeS003G019082P08LogH3 : Rat := ((4299582478329753642965865529842095012817450402439055 : Rat) / 29637426320089288020373074111792575337715077029465493)
def q11EdgeS003G019082P08LogH4 : Rat := ((73091079632064070771136468 : Rat) / 647424039194542940344190451)
def q11EdgeS003G019082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P08LogP1 : Rat := ((128341697457206130815281 : Rat) / 6539636759540837781254449)
def q11EdgeS003G019082P08LogP2 : Rat := ((16471591306197030624311760198793842409743108961 : Rat) / 42766848946737789351187697131013817226140082293601)
def q11EdgeS003G019082P08LogP3 : Rat := ((2113991988058686056162105581910944206415079460732010592884902546833041 : Rat) / 279679657461816808071023659595727065662431035386732642161361673138905480849)
def q11EdgeS003G019082P08LogP4 : Rat := ((271313320158385601472897504114935654634427990567087259146886446657140614653051665025918499521 : Rat) / 1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201)
def q11EdgeS003G019082P08LogP5 : Rat := ((34820812051877630221660428054369864259062558840432212962855736534657925202291143326525231123729988512399123937980401 : Rat) / 11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249)
def q11EdgeS003G019082P08LogP6 : Rat := ((4468962125576315849071462511927489374295147101849449683442384843112417500841662215877921966181776587300765275997896652532146320338729307681 : Rat) / 78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801)
theorem q11EdgeS003G019082P08LogH6_exact : hsum (q11EdgeS003G019082P08LogY ^ 2) 6 0 = q11EdgeS003G019082P08LogH6 := by
  have hBridge1 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt2 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge6 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge8 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P08LogH5_exact : hsum (q11EdgeS003G019082P08LogY ^ 2) 5 1 = q11EdgeS003G019082P08LogH5 := by
  have hBridge1 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt2 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge6 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge8 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128341697457206130815281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6539636759540837781254449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH6)) = q11EdgeS003G019082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 5 0 q11EdgeS003G019082P08LogH6 q11EdgeS003G019082P08LogH5 q11EdgeS003G019082P08LogH6_exact hBridge32
theorem q11EdgeS003G019082P08LogH4_exact : hsum (q11EdgeS003G019082P08LogY ^ 2) 4 2 = q11EdgeS003G019082P08LogH4 := by
  have hBridge1 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt2 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge6 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge8 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogH4 = N3.frac (73091079632064070771136468) (647424039194542940344190451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71936004354949215593798939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128341697457206130815281 : Int) * (1 : Int) * (71936004354949215593798939 : Int) = (128341697457206130815281 : Int) * 6539636759540837781254449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH5) = N3.frac (128341697457206130815281) (71936004354949215593798939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71936004354949215593798939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (647424039194542940344190451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71936004354949215593798939 + (128341697457206130815281 : Int) * 9) * (647424039194542940344190451 : Int) = (73091079632064070771136468 : Int) * 9 * 71936004354949215593798939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH5)) = N3.frac (73091079632064070771136468) (647424039194542940344190451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (647424039194542940344190451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (647424039194542940344190451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73091079632064070771136468 : Int) * 647424039194542940344190451 = (73091079632064070771136468 : Int) * 647424039194542940344190451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH5)) = q11EdgeS003G019082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 4 1 q11EdgeS003G019082P08LogH5 q11EdgeS003G019082P08LogH4 q11EdgeS003G019082P08LogH5_exact hBridge32
theorem q11EdgeS003G019082P08LogH3_exact : hsum (q11EdgeS003G019082P08LogY ^ 2) 3 3 = q11EdgeS003G019082P08LogH3 := by
  have hBridge1 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt2 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge6 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge8 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogH3 = N3.frac (4299582478329753642965865529842095012817450402439055) (29637426320089288020373074111792575337715077029465493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P08LogH4 = N3.frac (73091079632064070771136468) (647424039194542940344190451) := rfl
  have hInt19 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (647424039194542940344190451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4233918045727041145767582015970367905387868147066499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128341697457206130815281 : Int) * (73091079632064070771136468 : Int) * (4233918045727041145767582015970367905387868147066499 : Int) = (9380633228958928171183359124532443918511750767508 : Int) * 6539636759540837781254449 * 647424039194542940344190451 := rfl
  have hBridge23 : ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH4) = N3.frac (9380633228958928171183359124532443918511750767508) (4233918045727041145767582015970367905387868147066499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4233918045727041145767582015970367905387868147066499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29637426320089288020373074111792575337715077029465493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4233918045727041145767582015970367905387868147066499 + (9380633228958928171183359124532443918511750767508 : Int) * 7) * (29637426320089288020373074111792575337715077029465493 : Int) = (4299582478329753642965865529842095012817450402439055 : Int) * 7 * 4233918045727041145767582015970367905387868147066499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH4)) = N3.frac (4299582478329753642965865529842095012817450402439055) (29637426320089288020373074111792575337715077029465493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29637426320089288020373074111792575337715077029465493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29637426320089288020373074111792575337715077029465493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4299582478329753642965865529842095012817450402439055 : Int) * 29637426320089288020373074111792575337715077029465493 = (4299582478329753642965865529842095012817450402439055 : Int) * 29637426320089288020373074111792575337715077029465493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH4)) = q11EdgeS003G019082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 3 2 q11EdgeS003G019082P08LogH4 q11EdgeS003G019082P08LogH3 q11EdgeS003G019082P08LogH4_exact hBridge32
theorem q11EdgeS003G019082P08LogH2_exact : hsum (q11EdgeS003G019082P08LogY ^ 2) 2 4 = q11EdgeS003G019082P08LogH2 := by
  have hBridge1 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt2 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge6 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge8 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogH2 = N3.frac (28082440169881365268437409960436067783988233876715189586037135411435974889376) (138441430443599319995156711499884897502903362516432657869874028203758213020255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P08LogH3 = N3.frac (4299582478329753642965865529842095012817450402439055) (29637426320089288020373074111792575337715077029465493) := rfl
  have hInt19 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29637426320089288020373074111792575337715077029465493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27688286088719863999031342299976979500580672503286531573974805640751642604051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128341697457206130815281 : Int) * (4299582478329753642965865529842095012817450402439055 : Int) * (27688286088719863999031342299976979500580672503286531573974805640751642604051 : Int) = (78830816232300253881213532091817656681512274685731602412465954136866457065 : Int) * 6539636759540837781254449 * 29637426320089288020373074111792575337715077029465493 := rfl
  have hBridge23 : ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH3) = N3.frac (78830816232300253881213532091817656681512274685731602412465954136866457065) (27688286088719863999031342299976979500580672503286531573974805640751642604051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27688286088719863999031342299976979500580672503286531573974805640751642604051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138441430443599319995156711499884897502903362516432657869874028203758213020255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27688286088719863999031342299976979500580672503286531573974805640751642604051 + (78830816232300253881213532091817656681512274685731602412465954136866457065 : Int) * 5) * (138441430443599319995156711499884897502903362516432657869874028203758213020255 : Int) = (28082440169881365268437409960436067783988233876715189586037135411435974889376 : Int) * 5 * 27688286088719863999031342299976979500580672503286531573974805640751642604051 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH3)) = N3.frac (28082440169881365268437409960436067783988233876715189586037135411435974889376) (138441430443599319995156711499884897502903362516432657869874028203758213020255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138441430443599319995156711499884897502903362516432657869874028203758213020255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138441430443599319995156711499884897502903362516432657869874028203758213020255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28082440169881365268437409960436067783988233876715189586037135411435974889376 : Int) * 138441430443599319995156711499884897502903362516432657869874028203758213020255 = (28082440169881365268437409960436067783988233876715189586037135411435974889376 : Int) * 138441430443599319995156711499884897502903362516432657869874028203758213020255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH3)) = q11EdgeS003G019082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 2 3 q11EdgeS003G019082P08LogH3 q11EdgeS003G019082P08LogH2 q11EdgeS003G019082P08LogH3_exact hBridge32
theorem q11EdgeS003G019082P08LogH1_exact : hsum (q11EdgeS003G019082P08LogY ^ 2) 1 5 = q11EdgeS003G019082P08LogH1 := by
  have hBridge1 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt2 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge6 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge8 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogH1 = N3.frac (305389703897602388315330838511726193161134326571820616665601329025785923869792976043846077384980642821) (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P08LogH2 = N3.frac (28082440169881365268437409960436067783988233876715189586037135411435974889376) (138441430443599319995156711499884897502903362516432657869874028203758213020255) := rfl
  have hInt19 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138441430443599319995156711499884897502903362516432657869874028203758213020255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128341697457206130815281 : Int) * (28082440169881365268437409960436067783988233876715189586037135411435974889376 : Int) * (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 : Int) = (3604148040143006521151199210246796512055427057659730372454293709813063422794444728391712118665354656 : Int) * 6539636759540837781254449 * 138441430443599319995156711499884897502903362516432657869874028203758213020255 := rfl
  have hBridge23 : ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH2) = N3.frac (3604148040143006521151199210246796512055427057659730372454293709813063422794444728391712118665354656) (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 + (3604148040143006521151199210246796512055427057659730372454293709813063422794444728391712118665354656 : Int) * 3) * (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 : Int) = (305389703897602388315330838511726193161134326571820616665601329025785923869792976043846077384980642821 : Int) * 3 * 905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH2)) = N3.frac (305389703897602388315330838511726193161134326571820616665601329025785923869792976043846077384980642821) (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305389703897602388315330838511726193161134326571820616665601329025785923869792976043846077384980642821 : Int) * 905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 = (305389703897602388315330838511726193161134326571820616665601329025785923869792976043846077384980642821 : Int) * 905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH2)) = q11EdgeS003G019082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 1 4 q11EdgeS003G019082P08LogH2 q11EdgeS003G019082P08LogH1 q11EdgeS003G019082P08LogH2_exact hBridge32
theorem q11EdgeS003G019082P08LogH0_exact : hsum (q11EdgeS003G019082P08LogY ^ 2) 0 6 = q11EdgeS003G019082P08LogH0 := by
  have hBridge1 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt2 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge6 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge8 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P08LogH0 = N3.frac (5959897976735890353583154034379437726565754857751500699914528274193713232577625804071749968367247887209453819443154558059635956) (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P08LogH1 = N3.frac (305389703897602388315330838511726193161134326571820616665601329025785923869792976043846077384980642821) (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495) := rfl
  have hInt19 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128341697457206130815281 : Int) * (305389703897602388315330838511726193161134326571820616665601329025785923869792976043846077384980642821 : Int) * (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 : Int) = (39194232984171849657489658354778699123362307664692984671110782194318294170646407174601996255060000670668400882606096189747701 : Int) * 6539636759540837781254449 * 905356667572378145382538917904438189947236698542482658879441105947918581340995593946363095798945864495 := rfl
  have hBridge23 : ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH1) = N3.frac (39194232984171849657489658354778699123362307664692984671110782194318294170646407174601996255060000670668400882606096189747701) (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 + (39194232984171849657489658354778699123362307664692984671110782194318294170646407174601996255060000670668400882606096189747701 : Int) * 1) * (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 : Int) = (5959897976735890353583154034379437726565754857751500699914528274193713232577625804071749968367247887209453819443154558059635956 : Int) * 1 * 5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH1)) = N3.frac (5959897976735890353583154034379437726565754857751500699914528274193713232577625804071749968367247887209453819443154558059635956) (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5959897976735890353583154034379437726565754857751500699914528274193713232577625804071749968367247887209453819443154558059635956 : Int) * 5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 = (5959897976735890353583154034379437726565754857751500699914528274193713232577625804071749968367247887209453819443154558059635956 : Int) * 5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P08LogY ^ 2) * q11EdgeS003G019082P08LogH1)) = q11EdgeS003G019082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 0 5 q11EdgeS003G019082P08LogH1 q11EdgeS003G019082P08LogH0 q11EdgeS003G019082P08LogH1_exact hBridge32
theorem q11EdgeS003G019082P08LogP0_exact : (q11EdgeS003G019082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P08LogP0 := by
  have hBridge1 : q11EdgeS003G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P08LogP1_exact : (q11EdgeS003G019082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P08LogP1 := by
  have hBridge1 : q11EdgeS003G019082P08LogP1 = N3.frac (128341697457206130815281) (6539636759540837781254449) := rfl
  have hBridge2 : q11EdgeS003G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt4 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge8 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge10 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (128341697457206130815281 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 1 * 6539636759540837781254449 := rfl
  have hBridge15 : (q11EdgeS003G019082P08LogP0 * (q11EdgeS003G019082P08LogY ^ 2)) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128341697457206130815281 : Int) * 6539636759540837781254449 = (128341697457206130815281 : Int) * 6539636759540837781254449 := rfl
  have hBridge19 : (q11EdgeS003G019082P08LogP0 * (q11EdgeS003G019082P08LogY ^ 2)) = q11EdgeS003G019082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 0 q11EdgeS003G019082P08LogP0 q11EdgeS003G019082P08LogP1 q11EdgeS003G019082P08LogP0_exact hBridge19
theorem q11EdgeS003G019082P08LogP2_exact : (q11EdgeS003G019082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P08LogP2 := by
  have hBridge1 : q11EdgeS003G019082P08LogP2 = N3.frac (16471591306197030624311760198793842409743108961) (42766848946737789351187697131013817226140082293601) := rfl
  have hBridge2 : q11EdgeS003G019082P08LogP1 = N3.frac (128341697457206130815281) (6539636759540837781254449) := rfl
  have hBridge3 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt4 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge8 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge10 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge9.trans hBridge8
  have hInt11 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42766848946737789351187697131013817226140082293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128341697457206130815281 : Int) * (128341697457206130815281 : Int) * (42766848946737789351187697131013817226140082293601 : Int) = (16471591306197030624311760198793842409743108961 : Int) * 6539636759540837781254449 * 6539636759540837781254449 := rfl
  have hBridge15 : (q11EdgeS003G019082P08LogP1 * (q11EdgeS003G019082P08LogY ^ 2)) = N3.frac (16471591306197030624311760198793842409743108961) (42766848946737789351187697131013817226140082293601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42766848946737789351187697131013817226140082293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42766848946737789351187697131013817226140082293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16471591306197030624311760198793842409743108961 : Int) * 42766848946737789351187697131013817226140082293601 = (16471591306197030624311760198793842409743108961 : Int) * 42766848946737789351187697131013817226140082293601 := rfl
  have hBridge19 : (q11EdgeS003G019082P08LogP1 * (q11EdgeS003G019082P08LogY ^ 2)) = q11EdgeS003G019082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 1 q11EdgeS003G019082P08LogP1 q11EdgeS003G019082P08LogP2 q11EdgeS003G019082P08LogP1_exact hBridge19
theorem q11EdgeS003G019082P08LogP3_exact : (q11EdgeS003G019082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P08LogP3 := by
  have hBridge1 : q11EdgeS003G019082P08LogP3 = N3.frac (2113991988058686056162105581910944206415079460732010592884902546833041) (279679657461816808071023659595727065662431035386732642161361673138905480849) := rfl
  have hBridge2 : q11EdgeS003G019082P08LogP2 = N3.frac (16471591306197030624311760198793842409743108961) (42766848946737789351187697131013817226140082293601) := rfl
  have hBridge3 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt4 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge8 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge10 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge9.trans hBridge8
  have hInt11 : (42766848946737789351187697131013817226140082293601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (279679657461816808071023659595727065662431035386732642161361673138905480849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16471591306197030624311760198793842409743108961 : Int) * (128341697457206130815281 : Int) * (279679657461816808071023659595727065662431035386732642161361673138905480849 : Int) = (2113991988058686056162105581910944206415079460732010592884902546833041 : Int) * 42766848946737789351187697131013817226140082293601 * 6539636759540837781254449 := rfl
  have hBridge15 : (q11EdgeS003G019082P08LogP2 * (q11EdgeS003G019082P08LogY ^ 2)) = N3.frac (2113991988058686056162105581910944206415079460732010592884902546833041) (279679657461816808071023659595727065662431035386732642161361673138905480849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (279679657461816808071023659595727065662431035386732642161361673138905480849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (279679657461816808071023659595727065662431035386732642161361673138905480849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2113991988058686056162105581910944206415079460732010592884902546833041 : Int) * 279679657461816808071023659595727065662431035386732642161361673138905480849 = (2113991988058686056162105581910944206415079460732010592884902546833041 : Int) * 279679657461816808071023659595727065662431035386732642161361673138905480849 := rfl
  have hBridge19 : (q11EdgeS003G019082P08LogP2 * (q11EdgeS003G019082P08LogY ^ 2)) = q11EdgeS003G019082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 2 q11EdgeS003G019082P08LogP2 q11EdgeS003G019082P08LogP3 q11EdgeS003G019082P08LogP2_exact hBridge19
theorem q11EdgeS003G019082P08LogP4_exact : (q11EdgeS003G019082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P08LogP4 := by
  have hBridge1 : q11EdgeS003G019082P08LogP4 = N3.frac (271313320158385601472897504114935654634427990567087259146886446657140614653051665025918499521) (1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201) := rfl
  have hBridge2 : q11EdgeS003G019082P08LogP3 = N3.frac (2113991988058686056162105581910944206415079460732010592884902546833041) (279679657461816808071023659595727065662431035386732642161361673138905480849) := rfl
  have hBridge3 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt4 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge8 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge10 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge9.trans hBridge8
  have hInt11 : (279679657461816808071023659595727065662431035386732642161361673138905480849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2113991988058686056162105581910944206415079460732010592884902546833041 : Int) * (128341697457206130815281 : Int) * (1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201 : Int) = (271313320158385601472897504114935654634427990567087259146886446657140614653051665025918499521 : Int) * 279679657461816808071023659595727065662431035386732642161361673138905480849 * 6539636759540837781254449 := rfl
  have hBridge15 : (q11EdgeS003G019082P08LogP3 * (q11EdgeS003G019082P08LogY ^ 2)) = N3.frac (271313320158385601472897504114935654634427990567087259146886446657140614653051665025918499521) (1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271313320158385601472897504114935654634427990567087259146886446657140614653051665025918499521 : Int) * 1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201 = (271313320158385601472897504114935654634427990567087259146886446657140614653051665025918499521 : Int) * 1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201 := rfl
  have hBridge19 : (q11EdgeS003G019082P08LogP3 * (q11EdgeS003G019082P08LogY ^ 2)) = q11EdgeS003G019082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 3 q11EdgeS003G019082P08LogP3 q11EdgeS003G019082P08LogP4 q11EdgeS003G019082P08LogP3_exact hBridge19
theorem q11EdgeS003G019082P08LogP5_exact : (q11EdgeS003G019082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P08LogP5 := by
  have hBridge1 : q11EdgeS003G019082P08LogP5 = N3.frac (34820812051877630221660428054369864259062558840432212962855736534657925202291143326525231123729988512399123937980401) (11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249) := rfl
  have hBridge2 : q11EdgeS003G019082P08LogP4 = N3.frac (271313320158385601472897504114935654634427990567087259146886446657140614653051665025918499521) (1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201) := rfl
  have hBridge3 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt4 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge8 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge10 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge9.trans hBridge8
  have hInt11 : (1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (271313320158385601472897504114935654634427990567087259146886446657140614653051665025918499521 : Int) * (128341697457206130815281 : Int) * (11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249 : Int) = (34820812051877630221660428054369864259062558840432212962855736534657925202291143326525231123729988512399123937980401 : Int) * 1829003368833087162388967510918056949388356966752490219958466880702865820890900189790632516765547201 * 6539636759540837781254449 := rfl
  have hBridge15 : (q11EdgeS003G019082P08LogP4 * (q11EdgeS003G019082P08LogY ^ 2)) = N3.frac (34820812051877630221660428054369864259062558840432212962855736534657925202291143326525231123729988512399123937980401) (11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34820812051877630221660428054369864259062558840432212962855736534657925202291143326525231123729988512399123937980401 : Int) * 11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249 = (34820812051877630221660428054369864259062558840432212962855736534657925202291143326525231123729988512399123937980401 : Int) * 11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249 := rfl
  have hBridge19 : (q11EdgeS003G019082P08LogP4 * (q11EdgeS003G019082P08LogY ^ 2)) = q11EdgeS003G019082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 4 q11EdgeS003G019082P08LogP4 q11EdgeS003G019082P08LogP5 q11EdgeS003G019082P08LogP4_exact hBridge19
theorem q11EdgeS003G019082P08LogP6_exact : (q11EdgeS003G019082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P08LogP6 := by
  have hBridge1 : q11EdgeS003G019082P08LogP6 = N3.frac (4468962125576315849071462511927489374295147101849449683442384843112417500841662215877921966181776587300765275997896652532146320338729307681) (78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801) := rfl
  have hBridge2 : q11EdgeS003G019082P08LogP5 = N3.frac (34820812051877630221660428054369864259062558840432212962855736534657925202291143326525231123729988512399123937980401) (11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249) := rfl
  have hBridge3 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hInt4 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge8 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge10 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge9.trans hBridge8
  have hInt11 : (11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34820812051877630221660428054369864259062558840432212962855736534657925202291143326525231123729988512399123937980401 : Int) * (128341697457206130815281 : Int) * (78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801 : Int) = (4468962125576315849071462511927489374295147101849449683442384843112417500841662215877921966181776587300765275997896652532146320338729307681 : Int) * 11961017664144885866516493688938705105944227373912742859077611094948272602842382619994238327499369467755122057698077700747249 * 6539636759540837781254449 := rfl
  have hBridge15 : (q11EdgeS003G019082P08LogP5 * (q11EdgeS003G019082P08LogY ^ 2)) = N3.frac (4468962125576315849071462511927489374295147101849449683442384843112417500841662215877921966181776587300765275997896652532146320338729307681) (78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4468962125576315849071462511927489374295147101849449683442384843112417500841662215877921966181776587300765275997896652532146320338729307681 : Int) * 78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801 = (4468962125576315849071462511927489374295147101849449683442384843112417500841662215877921966181776587300765275997896652532146320338729307681 : Int) * 78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801 := rfl
  have hBridge19 : (q11EdgeS003G019082P08LogP5 * (q11EdgeS003G019082P08LogY ^ 2)) = q11EdgeS003G019082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08LogY ^ 2) 5 q11EdgeS003G019082P08LogP5 q11EdgeS003G019082P08LogP6 q11EdgeS003G019082P08LogP5_exact hBridge19
def q11EdgeS003G019082P08LogPositive : QI := ⟨((310100447717 : Rat) / 1099511627776), ((155050223877 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082P08LogPositive_exact : logPos q11EdgeS003G019082P08LogArgument q11EdgeS003G019082P08LogK = q11EdgeS003G019082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P08LogArgument q11EdgeS003G019082P08LogK q11EdgeS003G019082P08LogDown q11EdgeS003G019082P08LogUp q11EdgeS003G019082P08LogY q11EdgeS003G019082P08LogH0 q11EdgeS003G019082P08LogP6 q11EdgeS003G019082P08LogPositive
    q11EdgeS003G019082P08LogDown_exact q11EdgeS003G019082P08LogUp_exact q11EdgeS003G019082P08LogY_exact q11EdgeS003G019082P08LogH0_exact q11EdgeS003G019082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P08LogDown = N3.frac (1457759722617) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082P08LogUp = N3.frac (728879861309) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082P08LogY = N3.frac (358248094841) (2557271350393) := rfl
  have hBridge7 : q11EdgeS003G019082P08LogH0 = N3.frac (5959897976735890353583154034379437726565754857751500699914528274193713232577625804071749968367247887209453819443154558059635956) (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255) := rfl
  have hBridge8 : q11EdgeS003G019082P08LogP6 = N3.frac (4468962125576315849071462511927489374295147101849449683442384843112417500841662215877921966181776587300765275997896652532146320338729307681) (78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1457759722617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457759722616 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2557271350393 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2557271350392 rfl
  have hInt15 : (0 : Int) * 2557271350393 ≤ (358248094841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358248094841 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G019082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358248094841 : Int) * (5959897976735890353583154034379437726565754857751500699914528274193713232577625804071749968367247887209453819443154558059635956 : Int) * (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 : Int) = (2135122095612363258999034790688276581246981971502516086753057805767125430950425979951705166636468571015169282739680923923969902899021702996 : Int) * 2557271350393 * 5920703743751718503925664376024659027442392550086807715243417491999394938406979396897147972112187886538785418560548461869888255 := rfl
  have hBridge21 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0) = N3.frac (2135122095612363258999034790688276581246981971502516086753057805767125430950425979951705166636468571015169282739680923923969902899021702996) (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2135122095612363258999034790688276581246981971502516086753057805767125430950425979951705166636468571015169282739680923923969902899021702996 : Int) * (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 : Int) = (4270244191224726517998069581376553162493963943005032173506115611534250861900851959903410333272937142030338565479361847847939805798043405992 : Int) * 1 * 15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) = N3.frac (4270244191224726517998069581376553162493963943005032173506115611534250861900851959903410333272937142030338565479361847847939805798043405992) (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (200031582730997394375224697541749907543368157570649115273460203684321407603686007290757681316869100883201836828576007090936608878832003304640707911005869315344793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358248094841 : Int) * (4468962125576315849071462511927489374295147101849449683442384843112417500841662215877921966181776587300765275997896652532146320338729307681 : Int) * (200031582730997394375224697541749907543368157570649115273460203684321407603686007290757681316869100883201836828576007090936608878832003304640707911005869315344793 : Int) = (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721 : Int) * 2557271350393 * 78220710797959182169552221726144112319169227555462821277907530197021817116222896394659910859192848625758485629087786182215316692622933363891905760801 := rfl
  have hBridge31 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) = N3.frac (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721) (200031582730997394375224697541749907543368157570649115273460203684321407603686007290757681316869100883201836828576007090936608878832003304640707911005869315344793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2557271350393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (358248094841 : Int) * (358248094841 : Int) * (6539636759540837781254449 : Int) = (128341697457206130815281 : Int) * 2557271350393 * 2557271350393 := rfl
  have hBridge36 : (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) = N3.frac (128341697457206130815281) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G019082P08LogY ^ 2) = (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogY) := pow_two q11EdgeS003G019082P08LogY
  have hBridge38 : (q11EdgeS003G019082P08LogY ^ 2) = N3.frac (128341697457206130815281) (6539636759540837781254449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6539636759540837781254449 - (128341697457206130815281 : Int) * 1) * (6539636759540837781254449 : Int) = (6411295062083631650439168 : Int) * 1 * 6539636759540837781254449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2)) = N3.frac (6411295062083631650439168) (6539636759540837781254449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (200031582730997394375224697541749907543368157570649115273460203684321407603686007290757681316869100883201836828576007090936608878832003304640707911005869315344793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6539636759540837781254449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (196105922359220066332262040159557667593123453076913526119582028658785129514465578211021430086617011594743592107508135582184971109304448012631241257740163377790976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6411295062083631650439168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721 : Int) * 6539636759540837781254449 * (196105922359220066332262040159557667593123453076913526119582028658785129514465578211021430086617011594743592107508135582184971109304448012631241257740163377790976 : Int) = (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721 : Int) * 200031582730997394375224697541749907543368157570649115273460203684321407603686007290757681316869100883201836828576007090936608878832003304640707911005869315344793 * (6411295062083631650439168 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))) = N3.frac (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721) (196105922359220066332262040159557667593123453076913526119582028658785129514465578211021430086617011594743592107508135582184971109304448012631241257740163377790976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (196105922359220066332262040159557667593123453076913526119582028658785129514465578211021430086617011594743592107508135582184971109304448012631241257740163377790976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721 : Int) * (98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488 : Int) = (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721 : Int) * 1 * 196105922359220066332262040159557667593123453076913526119582028658785129514465578211021430086617011594743592107508135582184971109304448012631241257740163377790976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2)))) = N3.frac (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721) (98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G019082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G019082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G019082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G019082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((728879861309 : Int) * 1099511627776 - (1457759722617 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G019082P08LogUp - q11EdgeS003G019082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1457759722617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1457759722617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1457759722617 : Int) = (1 : Int) * 1099511627776 * (1457759722617 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G019082P08LogUp - q11EdgeS003G019082P08LogDown) / q11EdgeS003G019082P08LogDown) = N3.frac (1) (1457759722617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4270244191224726517998069581376553162493963943005032173506115611534250861900851959903410333272937142030338565479361847847939805798043405992 : Int) * 98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488 - (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721 : Int) * 15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215) * (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) = (138271694421744511267179867123848014688472533902997707593971405785834039568301341657278141677751236326709744501337480833635582436915772460409729774396727813771267 : Int) * 15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 * 98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) = N3.frac (138271694421744511267179867123848014688472533902997707593971405785834039568301341657278141677751236326709744501337480833635582436915772460409729774396727813771267) (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G019082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((138271694421744511267179867123848014688472533902997707593971405785834039568301341657278141677751236326709744501337480833635582436915772460409729774396727813771267 : Int) * 1 + (0 : Int) * 490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440) * (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) = (138271694421744511267179867123848014688472533902997707593971405785834039568301341657278141677751236326709744501337480833635582436915772460409729774396727813771267 : Int) * 490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) + ((q11EdgeS003G019082P08LogK : Rat) * L2.lo)) = N3.frac (138271694421744511267179867123848014688472533902997707593971405785834039568301341657278141677751236326709744501337480833635582436915772460409729774396727813771267) (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (163421601966016721943551700132964722994269544230761271766318357215654274595387981842517858405514176328952993422923446318487475924420373343859367714783469481492480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4270244191224726517998069581376553162493963943005032173506115611534250861900851959903410333272937142030338565479361847847939805798043405992 : Int) * 98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488 + (1600997167404300952081524743759575307077507606469407936697524912634558250466312002837920004618686293493197874787574020892852777769998264263529157773721 : Int) * 15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215) * (163421601966016721943551700132964722994269544230761271766318357215654274595387981842517858405514176328952993422923446318487475924420373343859367714783469481492480 : Int) = (46090564812584827647074292214887754042022762324590927886221828384269762898215641387313753902043478790965535812089819860503774215281433412703237472344006463836159 : Int) * 15140846058060847814648389410566273524174985241575293655335065260469569967678945262519298308773676221102776454092391491320728207727860334215 * 98052961179610033166131020079778833796561726538456763059791014329392564757232789105510715043308505797371796053754067791092485554652224006315620628870081688895488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) = N3.frac (46090564812584827647074292214887754042022762324590927886221828384269762898215641387313753902043478790965535812089819860503774215281433412703237472344006463836159) (163421601966016721943551700132964722994269544230761271766318357215654274595387981842517858405514176328952993422923446318487475924420373343859367714783469481492480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (163421601966016721943551700132964722994269544230761271766318357215654274595387981842517858405514176328952993422923446318487475924420373343859367714783469481492480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1457759722617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((46090564812584827647074292214887754042022762324590927886221828384269762898215641387313753902043478790965535812089819860503774215281433412703237472344006463836159 : Int) * 1457759722617 + (1 : Int) * 163421601966016721943551700132964722994269544230761271766318357215654274595387981842517858405514176328952993422923446318487475924420373343859367714783469481492480) * (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) = (138271694438090796805772458781769093701379568682388785479078116015787928345378845097320603136719434298676265387870354495063487710598213491599985927708753089228797 : Int) * 163421601966016721943551700132964722994269544230761271766318357215654274595387981842517858405514176328952993422923446318487475924420373343859367714783469481492480 * 1457759722617 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) + ((q11EdgeS003G019082P08LogUp - q11EdgeS003G019082P08LogDown) / q11EdgeS003G019082P08LogDown)) = N3.frac (138271694438090796805772458781769093701379568682388785479078116015787928345378845097320603136719434298676265387870354495063487710598213491599985927708753089228797) (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G019082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((138271694438090796805772458781769093701379568682388785479078116015787928345378845097320603136719434298676265387870354495063487710598213491599985927708753089228797 : Int) * 1 + (0 : Int) * 490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440) * (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Int) = (138271694438090796805772458781769093701379568682388785479078116015787928345378845097320603136719434298676265387870354495063487710598213491599985927708753089228797 : Int) * 490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) + ((q11EdgeS003G019082P08LogUp - q11EdgeS003G019082P08LogDown) / q11EdgeS003G019082P08LogDown)) + ((q11EdgeS003G019082P08LogK : Rat) * L2.hi)) = N3.frac (138271694438090796805772458781769093701379568682388785479078116015787928345378845097320603136719434298676265387870354495063487710598213491599985927708753089228797) (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (310100447717 : Int) * 490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 ≤ (138271694421744511267179867123848014688472533902997707593971405785834039568301341657278141677751236326709744501337480833635582436915772460409729774396727813771267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124507951558266309210850925678781820742541747205074939990425068188583918821043639334736033180673932058887857371115721947049128012287537038572309163387888401907712 rfl
  have hInt114 : (138271694421744511267179867123848014688472533902997707593971405785834039568301341657278141677751236326709744501337480833635582436915772460409729774396727813771267 : Int) * 1099511627776 < ((310100447717 : Int)+1) * 490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365756854339783856619804174720112348240266885487208875308530003458378904965120306192817542035868596927971122897654617008413299760973582993005793980962520042569727 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) + ((q11EdgeS003G019082P08LogK : Rat) * L2.lo))) = N3.frac (310100447717) 1099511627776 := root129_rdn_cert (310100447717 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((310100447754 : Int)-1) * 490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 < (138271694438090796805772458781769093701379568682388785479078116015787928345378845097320603136719434298676265387870354495063487710598213491599985927708753089228797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447905959857689661202551460942316861411160073827732061624994011603666065990468017650674510959474284259227084106936751486917240088017745780265720220336777857073151 rfl
  have hInt118 : (138271694438090796805772458781769093701379568682388785479078116015787928345378845097320603136719434298676265387870354495063487710598213491599985927708753089228797 : Int) * 1099511627776 ≤ (310100447754 : Int) * 490264805898050165830655100398894168982808632692283815298955071646962823786163945527553575216542528986858980268770338955462427773261120031578103144350408444477440 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42358846040360504628103639456577307571648558864551753673961060043296757795695927876879064257068244727631896161833587468545187685243374251312382924013630587404288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) + ((q11EdgeS003G019082P08LogUp - q11EdgeS003G019082P08LogDown) / q11EdgeS003G019082P08LogDown)) + ((q11EdgeS003G019082P08LogK : Rat) * L2.hi))) = N3.frac (310100447754) 1099511627776 := root129_rup_cert (310100447754 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G019082P08LogPositive.lo = N3.frac (310100447717) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G019082P08LogPositive.hi = N3.frac (155050223877) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (310100447717 : Int) * 1099511627776 = (310100447717 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) + ((q11EdgeS003G019082P08LogK : Rat) * L2.lo))) = q11EdgeS003G019082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (310100447754 : Int) * 549755813888 = (155050223877 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P08LogY * q11EdgeS003G019082P08LogP6) / ((1 : Rat) - (q11EdgeS003G019082P08LogY ^ 2))))) + ((q11EdgeS003G019082P08LogUp - q11EdgeS003G019082P08LogDown) / q11EdgeS003G019082P08LogDown)) + ((q11EdgeS003G019082P08LogK : Rat) * L2.hi))) = q11EdgeS003G019082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G019082P08LogValue : QI := ⟨((310100447717 : Rat) / 1099511627776), ((155050223877 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082P08LogValue_exact : logI q11EdgeS003G019082P08LogArgument = q11EdgeS003G019082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P08LogArgument q11EdgeS003G019082P08LogK q11EdgeS003G019082P08LogPositive q11EdgeS003G019082P08LogValue q11EdgeS003G019082P08LogK_exact q11EdgeS003G019082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P08LogArgument = N3.frac (2146952176343350834926101075786781045041761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (2146952176343350834926101075786781045041761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2146952176343350834926101075786781045041760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P08LogPositive.lo = N3.frac (310100447717) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G019082P08LogPositive.hi = N3.frac (155050223877) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G019082P08LogValue.lo = N3.frac (310100447717) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G019082P08LogValue.hi = N3.frac (155050223877) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (310100447717 : Int) * 1099511627776 = (310100447717 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G019082P08LogPositive.lo = q11EdgeS003G019082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (155050223877 : Int) * 549755813888 = (155050223877 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G019082P08LogPositive.hi = q11EdgeS003G019082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P08AtanMagnitude : Rat := ((1413953101856987588431 : Rat) / 384303008175000000000)
def q11EdgeS003G019082P08AtanReduced : Rat := ((384303008175000000000 : Rat) / 1413953101856987588431)
def q11EdgeS003G019082P08AtanRatio : Rat := ((123258930843012411569 : Rat) / 6040115415602950353724)
def q11EdgeS003G019082P08AtanDown : Rat := ((22437423519 : Rat) / 1099511627776)
def q11EdgeS003G019082P08AtanUp : Rat := ((701169485 : Rat) / 34359738368)
def q11EdgeS003G019082P08AtanIndex : Nat := 1
theorem q11EdgeS003G019082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P08AtanArgument = q11EdgeS003G019082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P08AtanArgument = N3.frac (1413953101856987588431) (384303008175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (0 : Int) * 384303008175000000000 ≤ (1413953101856987588431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1413953101856987588431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P08AtanMagnitude = N3.frac (1413953101856987588431) (384303008175000000000) := rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1413953101856987588431 : Int) * 384303008175000000000 = (1413953101856987588431 : Int) * 384303008175000000000 := rfl
  have hBridge11 : q11EdgeS003G019082P08AtanArgument = q11EdgeS003G019082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P08AtanMagnitude = q11EdgeS003G019082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P08AtanMagnitude = N3.frac (1413953101856987588431) (384303008175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (1 : Int) * 384303008175000000000 < (1413953101856987588431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029650093681987588430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384303008175000000000 * (1413953101856987588431 : Int) = (384303008175000000000 : Int) * 1 * (1413953101856987588431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P08AtanMagnitude) = N3.frac (384303008175000000000) (1413953101856987588431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P08AtanReduced = N3.frac (384303008175000000000) (1413953101856987588431) := rfl
  have hInt14 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384303008175000000000 : Int) * 1413953101856987588431 = (384303008175000000000 : Int) * 1413953101856987588431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P08AtanMagnitude) = q11EdgeS003G019082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P08AtanIndex_exact : atIdx q11EdgeS003G019082P08AtanReduced = q11EdgeS003G019082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P08AtanReduced = N3.frac (384303008175000000000) (1413953101856987588431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1413953101856987588431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1413953101856987588430 rfl
  have hInt12 : (1 : Int) * 1413953101856987588431 ≤ (384303008175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1660470963543012411569 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1413953101856987588431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1413953101856987588430 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (384303008175000000000 : Int) * 8 < (3 : Int) * 1413953101856987588431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1167435240170962765292 rfl
  have hBridge25 : q11EdgeS003G019082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P08AtanIndex]
theorem q11EdgeS003G019082P08AtanRatio_exact : (q11EdgeS003G019082P08AtanReduced - (q11EdgeS003G019082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P08AtanReduced * ((q11EdgeS003G019082P08AtanIndex : Rat) / 4)) = q11EdgeS003G019082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P08AtanReduced = N3.frac (384303008175000000000) (1413953101856987588431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5655812407427950353724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384303008175000000000 : Int) * 4 - (1 : Int) * 1413953101856987588431) * (5655812407427950353724 : Int) = (123258930843012411569 : Int) * 1413953101856987588431 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P08AtanReduced - ((q11EdgeS003G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (123258930843012411569) (5655812407427950353724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384303008175000000000 : Int) * (1 : Int) * (1413953101856987588431 : Int) = (96075752043750000000 : Int) * 1413953101856987588431 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P08AtanReduced * ((q11EdgeS003G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (96075752043750000000) (1413953101856987588431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1413953101856987588431 + (96075752043750000000 : Int) * 1) * (1413953101856987588431 : Int) = (1510028853900737588431 : Int) * 1 * 1413953101856987588431 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P08AtanReduced * ((q11EdgeS003G019082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1510028853900737588431) (1413953101856987588431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5655812407427950353724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1413953101856987588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6040115415602950353724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1510028853900737588431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (123258930843012411569 : Int) * 1413953101856987588431 * (6040115415602950353724 : Int) = (123258930843012411569 : Int) * 5655812407427950353724 * (1510028853900737588431 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P08AtanReduced - ((q11EdgeS003G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P08AtanReduced * ((q11EdgeS003G019082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (123258930843012411569) (6040115415602950353724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P08AtanRatio = N3.frac (123258930843012411569) (6040115415602950353724) := rfl
  have hInt35 : (6040115415602950353724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6040115415602950353724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (123258930843012411569 : Int) * 6040115415602950353724 = (123258930843012411569 : Int) * 6040115415602950353724 := rfl
  have hBridge38 : ((q11EdgeS003G019082P08AtanReduced - ((q11EdgeS003G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P08AtanReduced * ((q11EdgeS003G019082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P08AtanDown_exact : rdn q11EdgeS003G019082P08AtanRatio = q11EdgeS003G019082P08AtanDown := by
  have hBridge1 : q11EdgeS003G019082P08AtanRatio = N3.frac (123258930843012411569) (6040115415602950353724) := rfl
  have hInt2 : 0 < (6040115415602950353724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22437423519 : Int) * 6040115415602950353724 ≤ (123258930843012411569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5605890727166197305788 rfl
  have hInt4 : (123258930843012411569 : Int) * 1099511627776 < ((22437423519 : Int)+1) * 6040115415602950353724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434224688436753047935 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P08AtanRatio) = N3.frac (22437423519) 1099511627776 := root129_rdn_cert (22437423519 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22437423519 : Int) * 1099511627776 = (22437423519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P08AtanRatio) = q11EdgeS003G019082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P08AtanUp_exact : rup q11EdgeS003G019082P08AtanRatio = q11EdgeS003G019082P08AtanUp := by
  have hBridge1 : q11EdgeS003G019082P08AtanRatio = N3.frac (123258930843012411569) (6040115415602950353724) := rfl
  have hInt2 : 0 < (6040115415602950353724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22437423520 : Int)-1) * 6040115415602950353724 < (123258930843012411569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5605890727166197305787 rfl
  have hInt4 : (123258930843012411569 : Int) * 1099511627776 ≤ (22437423520 : Int) * 6040115415602950353724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434224688436753047936 rfl
  have hBridge5 : (rup q11EdgeS003G019082P08AtanRatio) = N3.frac (22437423520) 1099511627776 := root129_rup_cert (22437423520 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P08AtanUp = N3.frac (701169485) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22437423520 : Int) * 34359738368 = (701169485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P08AtanRatio) = q11EdgeS003G019082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P08AtanH0 : Rat := ((142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G019082P08AtanH1 : Rat := ((117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G019082P08AtanH2 : Rat := ((19429538491767340236106393056597260257253740373018272523749427577775412411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G019082P08AtanH3 : Rat := ((16071312709705452009347330115707413416739823639175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G019082P08AtanH4 : Rat := ((13293653073993382152677687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G019082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P08AtanP1 : Rat := ((503437974170974343361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G019082P08AtanP2 : Rat := ((253449793837374630084516607315725124776321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G019082P08AtanP3 : Rat := ((127596250763538981325074441355242738027193839431855274976354881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G019082P08AtanP4 : Rat := ((64236797996207703017940884367646662605779753497817741953634924140717464580282295041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G019082P08AtanP5 : Rat := ((32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G019082P08AtanP6 : Rat := ((16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G019082P08AtanH6_exact : hsum (-q11EdgeS003G019082P08AtanDown ^ 2) 6 0 = q11EdgeS003G019082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge8 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (-503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P08AtanH5_exact : hsum (-q11EdgeS003G019082P08AtanDown ^ 2) 5 1 = q11EdgeS003G019082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge8 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (-503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-503437974170974343361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH6)) = q11EdgeS003G019082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P08AtanDown ^ 2) 5 0 q11EdgeS003G019082P08AtanH6 q11EdgeS003G019082P08AtanH5 q11EdgeS003G019082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c1e32a6b485c7600 : q11EdgeS003G019082P08AtanH4 = N3.frac (13293653073993382152677687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanH4_exact : hsum (-q11EdgeS003G019082P08AtanDown ^ 2) 4 2 = q11EdgeS003G019082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge8 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (-503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P08AtanH4 = N3.frac (13293653073993382152677687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1e32a6b485c7600
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-503437974170974343361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-503437974170974343361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH5) = N3.frac (-503437974170974343361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-503437974170974343361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293653073993382152677687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH5)) = N3.frac (13293653073993382152677687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293653073993382152677687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293653073993382152677687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH5)) = q11EdgeS003G019082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P08AtanDown ^ 2) 4 1 q11EdgeS003G019082P08AtanH5 q11EdgeS003G019082P08AtanH4 q11EdgeS003G019082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1805f8ea05f81a30 : q11EdgeS003G019082P08AtanH3 = N3.frac (16071312709705452009347330115707413416739823639175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanH3_exact : hsum (-q11EdgeS003G019082P08AtanDown ^ 2) 3 3 = q11EdgeS003G019082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge8 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (-503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P08AtanH3 = N3.frac (16071312709705452009347330115707413416739823639175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1805f8ea05f81a30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P08AtanH4 = N3.frac (13293653073993382152677687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c1e32a6b485c7600
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-503437974170974343361 : Int) * (13293653073993382152677687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-743614419211441556171863453099971353633476223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH4) = N3.frac (-743614419211441556171863453099971353633476223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-743614419211441556171863453099971353633476223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071312709705452009347330115707413416739823639175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH4)) = N3.frac (16071312709705452009347330115707413416739823639175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071312709705452009347330115707413416739823639175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071312709705452009347330115707413416739823639175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH4)) = q11EdgeS003G019082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P08AtanDown ^ 2) 3 2 q11EdgeS003G019082P08AtanH4 q11EdgeS003G019082P08AtanH3 q11EdgeS003G019082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0138f214b995e3c8 : q11EdgeS003G019082P08AtanH2 = N3.frac (19429538491767340236106393056597260257253740373018272523749427577775412411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanH2_exact : hsum (-q11EdgeS003G019082P08AtanDown ^ 2) 2 4 = q11EdgeS003G019082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge8 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (-503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P08AtanH2 = N3.frac (19429538491767340236106393056597260257253740373018272523749427577775412411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0138f214b995e3c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P08AtanH3 = N3.frac (16071312709705452009347330115707413416739823639175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1805f8ea05f81a30
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-503437974170974343361 : Int) * (16071312709705452009347330115707413416739823639175 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-1155844158977477861975890314968683369716498522707203117648127288681025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH3) = N3.frac (-1155844158977477861975890314968683369716498522707203117648127288681025) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-1155844158977477861975890314968683369716498522707203117648127288681025 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19429538491767340236106393056597260257253740373018272523749427577775412411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH3)) = N3.frac (19429538491767340236106393056597260257253740373018272523749427577775412411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19429538491767340236106393056597260257253740373018272523749427577775412411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19429538491767340236106393056597260257253740373018272523749427577775412411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH3)) = q11EdgeS003G019082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P08AtanDown ^ 2) 2 3 q11EdgeS003G019082P08AtanH3 q11EdgeS003G019082P08AtanH2 q11EdgeS003G019082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_abf726d744c75341 : q11EdgeS003G019082P08AtanH1 = N3.frac (117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanH1_exact : hsum (-q11EdgeS003G019082P08AtanDown ^ 2) 1 5 = q11EdgeS003G019082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge8 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (-503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P08AtanH1 = N3.frac (117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abf726d744c75341
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P08AtanH2 = N3.frac (19429538491767340236106393056597260257253740373018272523749427577775412411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0138f214b995e3c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-503437974170974343361 : Int) * (19429538491767340236106393056597260257253740373018272523749427577775412411 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-9781567497372318033271279470114757294048428138829903581774253049817587709018071208101694853371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH2) = N3.frac (-9781567497372318033271279470114757294048428138829903581774253049817587709018071208101694853371) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-9781567497372318033271279470114757294048428138829903581774253049817587709018071208101694853371 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH2)) = N3.frac (117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH2)) = q11EdgeS003G019082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P08AtanDown ^ 2) 1 4 q11EdgeS003G019082P08AtanH2 q11EdgeS003G019082P08AtanH1 q11EdgeS003G019082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a36778dc1ba81d6d : q11EdgeS003G019082P08AtanH0 = N3.frac (142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanH0_exact : hsum (-q11EdgeS003G019082P08AtanDown ^ 2) 0 6 = q11EdgeS003G019082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge8 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (-503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P08AtanH0 = N3.frac (142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a36778dc1ba81d6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P08AtanH1 = N3.frac (117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abf726d744c75341
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-503437974170974343361 : Int) * (117449942273157937577626380000915022031266603445199412636341965671072632154808176037638609696951567 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-19709587001498837811346408849931491374411377321089756086267249297274603268174509832743450602319802326854173123748332229 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH1) = N3.frac (-19709587001498837811346408849931491374411377321089756086267249297274603268174509832743450602319802326854173123748332229) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-19709587001498837811346408849931491374411377321089756086267249297274603268174509832743450602319802326854173123748332229 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH1)) = N3.frac (142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P08AtanDown ^ 2)) * q11EdgeS003G019082P08AtanH1)) = q11EdgeS003G019082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P08AtanDown ^ 2) 0 5 q11EdgeS003G019082P08AtanH1 q11EdgeS003G019082P08AtanH0 q11EdgeS003G019082P08AtanH1_exact hBridge33
theorem q11EdgeS003G019082P08AtanP0_exact : (q11EdgeS003G019082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b3012e6fdfccb98 : q11EdgeS003G019082P08AtanP1 = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanP1_exact : (q11EdgeS003G019082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P08AtanP1 = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b3012e6fdfccb98
  have hBridge2 : q11EdgeS003G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge10 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (503437974170974343361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P08AtanP0 * (q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (503437974170974343361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (503437974170974343361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P08AtanP0 * (q11EdgeS003G019082P08AtanDown ^ 2)) = q11EdgeS003G019082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08AtanDown ^ 2) 0 q11EdgeS003G019082P08AtanP0 q11EdgeS003G019082P08AtanP1 q11EdgeS003G019082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aad1b89e83d2e465 : q11EdgeS003G019082P08AtanP2 = N3.frac (253449793837374630084516607315725124776321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanP2_exact : (q11EdgeS003G019082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P08AtanP2 = N3.frac (253449793837374630084516607315725124776321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aad1b89e83d2e465
  have hBridge2 : q11EdgeS003G019082P08AtanP1 = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b3012e6fdfccb98
  have hBridge3 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge10 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (503437974170974343361 : Int) * (503437974170974343361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (253449793837374630084516607315725124776321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P08AtanP1 * (q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (253449793837374630084516607315725124776321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253449793837374630084516607315725124776321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (253449793837374630084516607315725124776321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P08AtanP1 * (q11EdgeS003G019082P08AtanDown ^ 2)) = q11EdgeS003G019082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08AtanDown ^ 2) 1 q11EdgeS003G019082P08AtanP1 q11EdgeS003G019082P08AtanP2 q11EdgeS003G019082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d8a5549a675cc26 : q11EdgeS003G019082P08AtanP3 = N3.frac (127596250763538981325074441355242738027193839431855274976354881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanP3_exact : (q11EdgeS003G019082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P08AtanP3 = N3.frac (127596250763538981325074441355242738027193839431855274976354881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d8a5549a675cc26
  have hBridge2 : q11EdgeS003G019082P08AtanP2 = N3.frac (253449793837374630084516607315725124776321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aad1b89e83d2e465
  have hBridge3 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge10 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253449793837374630084516607315725124776321 : Int) * (503437974170974343361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (127596250763538981325074441355242738027193839431855274976354881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P08AtanP2 * (q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (127596250763538981325074441355242738027193839431855274976354881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127596250763538981325074441355242738027193839431855274976354881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (127596250763538981325074441355242738027193839431855274976354881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P08AtanP2 * (q11EdgeS003G019082P08AtanDown ^ 2)) = q11EdgeS003G019082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08AtanDown ^ 2) 2 q11EdgeS003G019082P08AtanP2 q11EdgeS003G019082P08AtanP3 q11EdgeS003G019082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31b736ff601e32ee : q11EdgeS003G019082P08AtanP4 = N3.frac (64236797996207703017940884367646662605779753497817741953634924140717464580282295041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanP4_exact : (q11EdgeS003G019082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P08AtanP4 = N3.frac (64236797996207703017940884367646662605779753497817741953634924140717464580282295041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b736ff601e32ee
  have hBridge2 : q11EdgeS003G019082P08AtanP3 = N3.frac (127596250763538981325074441355242738027193839431855274976354881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d8a5549a675cc26
  have hBridge3 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge10 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127596250763538981325074441355242738027193839431855274976354881 : Int) * (503437974170974343361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (64236797996207703017940884367646662605779753497817741953634924140717464580282295041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P08AtanP3 * (q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (64236797996207703017940884367646662605779753497817741953634924140717464580282295041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64236797996207703017940884367646662605779753497817741953634924140717464580282295041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (64236797996207703017940884367646662605779753497817741953634924140717464580282295041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P08AtanP3 * (q11EdgeS003G019082P08AtanDown ^ 2)) = q11EdgeS003G019082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08AtanDown ^ 2) 3 q11EdgeS003G019082P08AtanP3 q11EdgeS003G019082P08AtanP4 q11EdgeS003G019082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6f59d4dce3848667 : q11EdgeS003G019082P08AtanP5 = N3.frac (32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanP5_exact : (q11EdgeS003G019082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P08AtanP5 = N3.frac (32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f59d4dce3848667
  have hBridge2 : q11EdgeS003G019082P08AtanP4 = N3.frac (64236797996207703017940884367646662605779753497817741953634924140717464580282295041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b736ff601e32ee
  have hBridge3 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge10 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64236797996207703017940884367646662605779753497817741953634924140717464580282295041 : Int) * (503437974170974343361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P08AtanP4 * (q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P08AtanP4 * (q11EdgeS003G019082P08AtanDown ^ 2)) = q11EdgeS003G019082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08AtanDown ^ 2) 4 q11EdgeS003G019082P08AtanP4 q11EdgeS003G019082P08AtanP5 q11EdgeS003G019082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1091f6e2588a758 : q11EdgeS003G019082P08AtanP6 = N3.frac (16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanP6_exact : (q11EdgeS003G019082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P08AtanP6 = N3.frac (16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1091f6e2588a758
  have hBridge2 : q11EdgeS003G019082P08AtanP5 = N3.frac (32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f59d4dce3848667
  have hBridge3 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22437423519 : Int) * (22437423519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (503437974170974343361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P08AtanDown ^ 2) = (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanDown) := pow_two q11EdgeS003G019082P08AtanDown
  have hBridge10 : (q11EdgeS003G019082P08AtanDown ^ 2) = N3.frac (503437974170974343361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32339243450440910047560657069478847677189337643047083988070599522024963736790294633549827796649041572801 : Int) * (503437974170974343361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P08AtanP5 * (q11EdgeS003G019082P08AtanDown ^ 2)) = N3.frac (16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P08AtanP5 * (q11EdgeS003G019082P08AtanDown ^ 2)) = q11EdgeS003G019082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P08AtanDown ^ 2) 5 q11EdgeS003G019082P08AtanP5 q11EdgeS003G019082P08AtanP6 q11EdgeS003G019082P08AtanP5_exact hBridge19
def q11EdgeS003G019082P08AtanSeries : QI := ⟨((50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127 : Rat) / (715 * 2 ^ 520)), ((50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G019082P08AtanShifted : QI := ⟨((62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423 : Rat) / (68187713623046875 * 2 ^ 520)), ((62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G019082P08AtanPositive : QI := ⟨((305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879 : Rat) / (68187713623046875 * 2 ^ 520)), ((305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G019082P08AtanValue : QI := ⟨((1435317627785 : Rat) / 1099511627776), ((1435317627787 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_660d76e87926c666 : q11EdgeS003G019082P08AtanSeries.lo = N3.frac (50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f79e72612495762d : q11EdgeS003G019082P08AtanSeries.hi = N3.frac (50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanSeries_exact : atser q11EdgeS003G019082P08AtanRatio = q11EdgeS003G019082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P08AtanRatio q11EdgeS003G019082P08AtanDown q11EdgeS003G019082P08AtanUp q11EdgeS003G019082P08AtanH0 q11EdgeS003G019082P08AtanP6 q11EdgeS003G019082P08AtanSeries
    q11EdgeS003G019082P08AtanDown_exact q11EdgeS003G019082P08AtanUp_exact q11EdgeS003G019082P08AtanH0_exact q11EdgeS003G019082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P08AtanDown = N3.frac (22437423519) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082P08AtanUp = N3.frac (701169485) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G019082P08AtanH0 = N3.frac (142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a36778dc1ba81d6d
  have hBridge7 : q11EdgeS003G019082P08AtanP6 = N3.frac (16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1091f6e2588a758
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22437423519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22437423519 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G019082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (22437423519 : Int) * (142004033707778473593264208051315721596759407228286203449599997360438344607658091194797750979805260926647820285377363803451 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (3186204645707777496643426781711500530649585757928447463343273911917437233449294482884801868282587855555499536701211354393770760764069 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanH0) = N3.frac (3186204645707777496643426781711500530649585757928447463343273911917437233449294482884801868282587855555499536701211354393770760764069) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22437423519 : Int) * (16280803208911922074790835378480158932730654693503946251152597384399804031660993825124955196722781406459404264253641652524161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (365299276827851030760407166726767984512108730512293180134923169410670046678981403486772442844769007252388135757493550195743635737142559 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanP6) = N3.frac (365299276827851030760407166726767984512108730512293180134923169410670046678981403486772442844769007252388135757493550195743635737142559) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (365299276827851030760407166726767984512108730512293180134923169410670046678981403486772442844769007252388135757493550195743635737142559 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (365299276827851030760407166726767984512108730512293180134923169410670046678981403486772442844769007252388135757493550195743635737142559 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanP6) / (13 : Rat)) = N3.frac (365299276827851030760407166726767984512108730512293180134923169410670046678981403486772442844769007252388135757493550195743635737142559) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3186204645707777496643426781711500530649585757928447463343273911917437233449294482884801868282587855555499536701211354393770760764069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (365299276827851030760407166726767984512108730512293180134923169410670046678981403486772442844769007252388135757493550195743635737142559 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanH0) - ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanP6) / (13 : Rat))) = N3.frac (50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3186204645707777496643426781711500530649585757928447463343273911917437233449294482884801868282587855555499536701211354393770760764069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (365299276827851030760407166726767984512108730512293180134923169410670046678981403486772442844769007252388135757493550195743635737142559 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (50074505816038782996285226950163906355192451801479988743824241917501121311230612647517475939693607957135231202969510516635045283320809402872317288295874312617 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanH0) + ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanP6) / (13 : Rat))) = N3.frac (50074505816038782996285226950163906355192451801479988743824241917501121311230612647517475939693607957135231202969510516635045283320809402872317288295874312617) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((701169485 : Int) * 1099511627776 - (22437423519 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G019082P08AtanUp - q11EdgeS003G019082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((50074505816038782996285226950163906355192451801479988743824241917501121311230612647517475939693607957135231202969510516635045283320809402872317288295874312617 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanH0) + ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P08AtanUp - q11EdgeS003G019082P08AtanDown)) = N3.frac (50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G019082P08AtanSeries.lo = N3.frac (50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_660d76e87926c666
  have hBridge52 : q11EdgeS003G019082P08AtanSeries.hi = N3.frac (50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f79e72612495762d
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanH0) - ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanP6) / (13 : Rat))) = q11EdgeS003G019082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanH0) + ((q11EdgeS003G019082P08AtanDown * q11EdgeS003G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P08AtanUp - q11EdgeS003G019082P08AtanDown)) = q11EdgeS003G019082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7af5d4dc1a29db63 : q11EdgeS003G019082P08AtanShifted.lo = N3.frac (62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb977d45f32dae93 : q11EdgeS003G019082P08AtanShifted.hi = N3.frac (62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanShifted_exact : atanS q11EdgeS003G019082P08AtanReduced = q11EdgeS003G019082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P08AtanReduced q11EdgeS003G019082P08AtanRatio q11EdgeS003G019082P08AtanIndex q11EdgeS003G019082P08AtanSeries q11EdgeS003G019082P08AtanShifted
    q11EdgeS003G019082P08AtanIndex_exact q11EdgeS003G019082P08AtanRatio_exact q11EdgeS003G019082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P08AtanSeries.lo = N3.frac (50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_660d76e87926c666
  have hBridge9 : q11EdgeS003G019082P08AtanSeries.hi = N3.frac (50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f79e72612495762d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (50074505816038782996245044029712842741808807013140044265527909957144769061415771098882302234558920002751686234256585925837282588387485112350785488364788631127 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P08AtanSeries.lo) = N3.frac (62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (50074505818270833209761161395601748374494565710090236415829696290365418537362753440773608358079626820825627962348786772386851018691054705483008412289871788457 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P08AtanSeries.hi) = N3.frac (62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P08AtanShifted.lo = N3.frac (62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7af5d4dc1a29db63
  have hBridge21 : q11EdgeS003G019082P08AtanShifted.hi = N3.frac (62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb977d45f32dae93
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P08AtanSeries.lo) = q11EdgeS003G019082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P08AtanSeries.hi) = q11EdgeS003G019082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_405a549b795248dd : q11EdgeS003G019082P08AtanPositive.lo = N3.frac (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49a4e2c9b18e9225 : q11EdgeS003G019082P08AtanPositive.hi = N3.frac (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P08AtanPositive_exact : atanP q11EdgeS003G019082P08AtanMagnitude = q11EdgeS003G019082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P08AtanMagnitude q11EdgeS003G019082P08AtanReduced q11EdgeS003G019082P08AtanShifted q11EdgeS003G019082P08AtanPositive
    q11EdgeS003G019082P08AtanReduced_exact q11EdgeS003G019082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P08AtanMagnitude = N3.frac (1413953101856987588431) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (1 : Int) * 384303008175000000000 < (1413953101856987588431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029650093681987588430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P08AtanShifted.lo = N3.frac (62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7af5d4dc1a29db63
  have hBridge24 : q11EdgeS003G019082P08AtanShifted.hi = N3.frac (62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb977d45f32dae93
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (62112103144093768153483925682278291565550851539544900722522535690499204465611561338948434040334593158688020599622344371293972191593684323683001477406830479384237832581828441 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P08AtanShifted.hi) = N3.frac (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (62112103143880903256859890067036068629025714804745192518191191794317801034323412104633613798439868227415363980439267431390871673085871975638723795546394940362174536242016423 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P08AtanShifted.lo) = N3.frac (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P08AtanPositive.lo = N3.frac (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_405a549b795248dd
  have hBridge46 : q11EdgeS003G019082P08AtanPositive.hi = N3.frac (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49a4e2c9b18e9225
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P08AtanShifted.hi) = q11EdgeS003G019082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P08AtanShifted.lo) = q11EdgeS003G019082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P08AtanValue_exact : atanI q11EdgeS003G019082P08AtanArgument = q11EdgeS003G019082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P08AtanArgument q11EdgeS003G019082P08AtanMagnitude q11EdgeS003G019082P08AtanPositive q11EdgeS003G019082P08AtanValue
    q11EdgeS003G019082P08AtanMagnitude_exact q11EdgeS003G019082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P08AtanArgument = N3.frac (1413953101856987588431) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (0 : Int) * 384303008175000000000 ≤ (1413953101856987588431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1413953101856987588431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P08AtanPositive.lo = N3.frac (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_405a549b795248dd
  have hBridge10 : q11EdgeS003G019082P08AtanPositive.hi = N3.frac (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49a4e2c9b18e9225
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1435317627785 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 116233499882649950481458570921267028945179462906125674101008129706841593055849932161086260334019235543087317728344166956750947710348656736760807108645416890046939637538095104 rfl
  have hInt13 : (305528737783850627560372719204474064893646494713342822418553374256685194807161480765950073066012825118878278225740403159027126466497301317699598077809279745115522798087155879 : Int) * 1099511627776 < ((1435317627785 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117813928581924193224484492401906310438310443385953458347047203112031973387084298513067551267282911693201080186776378120408086132682148866552182613994967109953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P08AtanPositive.lo) = N3.frac (1435317627785) 1099511627776 := root129_rdn_cert (1435317627785 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1435317627787 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 116233501688228518416043850545343519180481161324957858435357791270568853499797289765481059255331131170397578503207981134653259243471819329834534659530250368465351245134036991 rfl
  have hInt17 : (305528737784063492458166991962039158548701346764758397319802167684326993900689906664359261140122221203521703902929990835111668974580716391129670928884869312154151043040169817 : Int) * 1099511627776 ≤ (1435317627787 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117813926776345625289899212777829820203008744967121274012697541548304712943136940908672752345971016065890819411912563942505774599558986273478455063110133631534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS003G019082P08AtanPositive.hi) = N3.frac (1435317627787) 1099511627776 := root129_rup_cert (1435317627787 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P08AtanValue.lo = N3.frac (1435317627785) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082P08AtanValue.hi = N3.frac (1435317627787) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1435317627785 : Int) * 1099511627776 = (1435317627785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P08AtanPositive.lo) = q11EdgeS003G019082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1435317627787 : Int) * 1099511627776 = (1435317627787 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P08AtanPositive.hi) = q11EdgeS003G019082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P08 : EV := ⟨⟨((-153989901437 : Rat) / 274877906944), ((-307979802863 : Rat) / 549755813888)⟩, ⟨((310100447717 : Rat) / 2199023255552), ((155050223877 : Rat) / 1099511627776)⟩, ⟨((1435317627785 : Rat) / 1099511627776), ((1435317627787 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G019082P08AtU_exact : edge q11EdgeS003G019082P08U q11EdgeS003G019082Y = q11EdgeS003G019082P08 := by
  refine q11Edge082_exact q11EdgeS003G019082P08U q11EdgeS003G019082Y q11EdgeS003G019082P08LogArgument q11EdgeS003G019082P08AtanArgument q11EdgeS003G019082P08LogValue q11EdgeS003G019082P08AtanValue q11EdgeS003G019082P08
    q11EdgeS003G019082P08LogArgument_exact q11EdgeS003G019082P08AtanArgument_exact q11EdgeS003G019082P08LogValue_exact q11EdgeS003G019082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P08U = N3.frac (1413953101856987588431) (1272530280062142845000) := rfl
  have hBridge5 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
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
  have hInt17 : 0 < (1272530280062142845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272530280062142844999 rfl
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (1413953101856987588431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1413953101856987588431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P08LogValue.lo = N3.frac (310100447717) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G019082P08LogValue.hi = N3.frac (155050223877) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (310100447717 : Int) * (2199023255552 : Int) = (310100447717 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.lo) = N3.frac (310100447717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (155050223877 : Int) * (1099511627776 : Int) = (155050223877 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.hi) = N3.frac (155050223877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P08AtanValue.lo = N3.frac (1435317627785) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082P08AtanValue.hi = N3.frac (1435317627787) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((310100447717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1888922807835 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1888922807835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (559664735850150335176232665088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1413953101856987588431 : Int) * (-1888922807835 : Int) * (559664735850150335176232665088000 : Int) = (-534169652661341749630765976431377 : Int) * 1272530280062142845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.lo) - (1 : Rat))) = N3.frac (-534169652661341749630765976431377) (559664735850150335176232665088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (1435317627785 : Int) * (4372380748829299493564317696 : Int) = (1723740256388688944194921875 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P08AtanValue.lo) = N3.frac (1723740256388688944194921875) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (559664735850150335176232665088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (559664735850150335176232665088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-534169652661341749630765976431377 : Int) * 4372380748829299493564317696 + (1723740256388688944194921875 : Int) * 559664735850150335176232665088000) * (559664735850150335176232665088000 : Int) = (-313530899843589564773815976431377 : Int) * 559664735850150335176232665088000 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P08AtanValue.lo)) = N3.frac (-313530899843589564773815976431377) (559664735850150335176232665088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((155050223877 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-944461403899 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.hi) - (1 : Rat)) = N3.frac (-944461403899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1413953101856987588431 : Int) * (-944461403899 : Int) * (1399161839625375837940581662720000 : Int) = (-1335424131627196241692560670692469 : Int) * 1272530280062142845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1335424131627196241692560670692469) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (1435317627787 : Int) * (4372380748829299493564317696 : Int) = (1723740256391090837996015625 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P08AtanValue.hi) = N3.frac (1723740256391090837996015625) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1335424131627196241692560670692469 : Int) * 4372380748829299493564317696 + (1723740256391090837996015625 : Int) * 1399161839625375837940581662720000) * (1399161839625375837940581662720000 : Int) = (-783827249582047173533835670692469 : Int) * 1399161839625375837940581662720000 * 4372380748829299493564317696 := rfl
  have hBridge77 : ((q11EdgeS003G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P08AtanValue.hi)) = N3.frac (-783827249582047173533835670692469) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (559664735850150335176232665088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-615959605748 : Int) * 559664735850150335176232665088000 ≤ (-313530899843589564773815976431377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217975898376534978385626894696448 rfl
  have hInt80 : (-313530899843589564773815976431377 : Int) * 1099511627776 < ((-615959605748 : Int)+1) * 559664735850150335176232665088000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341688837473615356790605770391551 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P08AtanValue.lo))) = N3.frac (-615959605748) 1099511627776 := root129_rdn_cert (-615959605748 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1399161839625375837940581662720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-615959605726 : Int)-1) * 1399161839625375837940581662720000 < (-783827249582047173533835670692469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768803083465324126088007103021055 rfl
  have hInt84 : (-783827249582047173533835670692469 : Int) * 1099511627776 ≤ (-615959605726 : Int) * 1399161839625375837940581662720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 630358756160051711852574559698944 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P08AtanValue.hi))) = N3.frac (-615959605726) 1099511627776 := root129_rup_cert (-615959605726 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P08.g.lo = N3.frac (-153989901437) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-615959605748 : Int) * 274877906944 = (-153989901437 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P08AtanValue.lo))) = q11EdgeS003G019082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P08.g.hi = N3.frac (-307979802863) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-615959605726 : Int) * 549755813888 = (-307979802863 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P08AtanValue.hi))) = q11EdgeS003G019082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P08.l.lo = N3.frac (310100447717) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (310100447717 : Int) * 2199023255552 = (310100447717 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.lo) = q11EdgeS003G019082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P08.l.hi = N3.frac (155050223877) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (155050223877 : Int) * 1099511627776 = (155050223877 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P08LogValue.hi) = q11EdgeS003G019082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P08.a.lo = N3.frac (1435317627785) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1435317627785 : Int) * 1099511627776 = (1435317627785 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082P08AtanValue.lo = q11EdgeS003G019082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P08.a.hi = N3.frac (1435317627787) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1435317627787 : Int) * 1099511627776 = (1435317627787 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G019082P08AtanValue.hi = q11EdgeS003G019082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P08_exact : edge (q11EdgeS003G019082X - pinnedEdge 8) q11EdgeS003G019082Y = q11EdgeS003G019082P08 := by
  rw [q11EdgeS003G019082P08U_exact]
  exact q11EdgeS003G019082P08AtU_exact

end Li2Lean.P0.Q11Data
end
