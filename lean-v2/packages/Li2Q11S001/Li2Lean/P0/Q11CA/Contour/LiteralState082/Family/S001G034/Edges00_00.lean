/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G034.Coordinates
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
def q11EdgeS001G034082P00U : Rat := ((431018093952313304679 : Rat) / 200654437900266605000)
def q11EdgeS001G034082P00LogArgument : Rat := ((186462984872842799605541744562637883293041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082P00AtanArgument : Rat := ((47890899328034811631 : Rat) / 2910999910000000000)
theorem q11EdgeS001G034082P00U_exact : q11EdgeS001G034082X - pinnedEdge 0 = q11EdgeS001G034082P00U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (8 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (431018093952313304679 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 0) = N3.frac (431018093952313304679) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P00U = N3.frac (431018093952313304679) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (431018093952313304679 : Int) * 200654437900266605000 = (431018093952313304679 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 0) = q11EdgeS001G034082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P00LogArgument_exact : q11EdgeS001G034082P00U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P00LogArgument := by
  have hBridge1 : q11EdgeS001G034082P00U = N3.frac (431018093952313304679) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (431018093952313304679 : Int) * (431018093952313304679 : Int) * (40262203449071947362832730078226025000000 : Int) = (185776597314285178949441744562637883293041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082P00U * q11EdgeS001G034082P00U) = N3.frac (185776597314285178949441744562637883293041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00U ^ 2) = (q11EdgeS001G034082P00U * q11EdgeS001G034082P00U) := pow_two q11EdgeS001G034082P00U
  have hBridge8 : (q11EdgeS001G034082P00U ^ 2) = N3.frac (185776597314285178949441744562637883293041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt10 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239799838000000 : Int) * (5239799838000000 : Int) * (1610488137962877894513309203129041 : Int) = (27455502342304826244000000000000 : Int) * 40130887580053321 * 40130887580053321 := rfl
  have hBridge14 : (q11EdgeS001G034082Y * q11EdgeS001G034082Y) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G034082Y ^ 2) = (q11EdgeS001G034082Y * q11EdgeS001G034082Y) := pow_two q11EdgeS001G034082Y
  have hBridge16 : (q11EdgeS001G034082Y ^ 2) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := hBridge15.trans hBridge14
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((185776597314285178949441744562637883293041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (186462984872842799605541744562637883293041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P00U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (186462984872842799605541744562637883293041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P00LogArgument = N3.frac (186462984872842799605541744562637883293041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186462984872842799605541744562637883293041 : Int) * 40262203449071947362832730078226025000000 = (186462984872842799605541744562637883293041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082P00U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P00AtanArgument_exact : q11EdgeS001G034082P00U / q11EdgeS001G034082Y = q11EdgeS001G034082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P00U = N3.frac (431018093952313304679) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2910999910000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (431018093952313304679 : Int) * 40130887580053321 * (2910999910000000000 : Int) = (47890899328034811631 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P00U / q11EdgeS001G034082Y) = N3.frac (47890899328034811631) (2910999910000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P00AtanArgument = N3.frac (47890899328034811631) (2910999910000000000) := rfl
  have hInt10 : (2910999910000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2910999910000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47890899328034811631 : Int) * 2910999910000000000 = (47890899328034811631 : Int) * 2910999910000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P00U / q11EdgeS001G034082Y) = q11EdgeS001G034082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P00LogK : Int := 2
def q11EdgeS001G034082P00LogDown : Rat := ((79563695311 : Rat) / 68719476736)
def q11EdgeS001G034082P00LogUp : Rat := ((1273019124977 : Rat) / 1099511627776)
def q11EdgeS001G034082P00LogY : Rat := ((10844218575 : Rat) / 148283172047)
theorem q11EdgeS001G034082P00LogK_exact : logRed q11EdgeS001G034082P00LogArgument = q11EdgeS001G034082P00LogK := by
  have hBridge1 : q11EdgeS001G034082P00LogArgument = N3.frac (186462984872842799605541744562637883293041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5071779027183692526187560798503881844561 : Int) * 186462984872842799605541744562637883293041 + (-23488507210500244012326729930844622302799 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P00LogArgument.num = (186462984872842799605541744562637883293041 : Int) ∧ q11EdgeS001G034082P00LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (5071779027183692526187560798503881844561) (-23488507210500244012326729930844622302799) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186462984872842799605541744562637883293041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186462984872842799605541744562637883293041 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186462984872842799605541744562637883293041 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (322097627592575578902661840625808200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186462984872842799605541744562637883293041 : Int) * 1 * (322097627592575578902661840625808200000000 : Int) = (186462984872842799605541744562637883293041 : Int) * 40262203449071947362832730078226025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P00LogArgument / pow2z (3 : Int)) = N3.frac (186462984872842799605541744562637883293041) (322097627592575578902661840625808200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (322097627592575578902661840625808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322097627592575578902661840625808199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (186462984872842799605541744562637883293041 : Int) * 3 ≤ (4 : Int) * 322097627592575578902661840625808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 729001555751773916794022128815319150120877 rfl
  have hBridge42 : (q11EdgeS001G034082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (322097627592575578902661840625808200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322097627592575578902661840625808199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186462984872842799605541744562637883293041 : Int) * 3 < (2 : Int) * 322097627592575578902661840625808200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84806300566622758988698447563702750120876 rfl
  have hBridge46 : (q11EdgeS001G034082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186462984872842799605541744562637883293041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G034082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS001G034082P00LogDown_exact : rdn (q11EdgeS001G034082P00LogArgument / pow2z q11EdgeS001G034082P00LogK) = q11EdgeS001G034082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogArgument = N3.frac (186462984872842799605541744562637883293041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161048813796287789451330920312904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186462984872842799605541744562637883293041 : Int) * 1 * (161048813796287789451330920312904100000000 : Int) = (186462984872842799605541744562637883293041 : Int) * 40262203449071947362832730078226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P00LogArgument / pow2z q11EdgeS001G034082P00LogK) = N3.frac (186462984872842799605541744562637883293041) (161048813796287789451330920312904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161048813796287789451330920312904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273019124976 : Int) * 161048813796287789451330920312904100000000 ≤ (186462984872842799605541744562637883293041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138012526443562959038814748571823523106816 rfl
  have hInt18 : (186462984872842799605541744562637883293041 : Int) * 1099511627776 < ((1273019124976 : Int)+1) * 161048813796287789451330920312904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23036287352724830412516171741080576893183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P00LogArgument / pow2z q11EdgeS001G034082P00LogK)) = N3.frac (1273019124976) 1099511627776 := root129_rdn_cert (1273019124976 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P00LogDown = N3.frac (79563695311) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273019124976 : Int) * 68719476736 = (79563695311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P00LogArgument / pow2z q11EdgeS001G034082P00LogK)) = q11EdgeS001G034082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P00LogUp_exact : rup (q11EdgeS001G034082P00LogArgument / pow2z q11EdgeS001G034082P00LogK) = q11EdgeS001G034082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogArgument = N3.frac (186462984872842799605541744562637883293041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161048813796287789451330920312904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186462984872842799605541744562637883293041 : Int) * 1 * (161048813796287789451330920312904100000000 : Int) = (186462984872842799605541744562637883293041 : Int) * 40262203449071947362832730078226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P00LogArgument / pow2z q11EdgeS001G034082P00LogK) = N3.frac (186462984872842799605541744562637883293041) (161048813796287789451330920312904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161048813796287789451330920312904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273019124977 : Int)-1) * 161048813796287789451330920312904100000000 < (186462984872842799605541744562637883293041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138012526443562959038814748571823523106815 rfl
  have hInt18 : (186462984872842799605541744562637883293041 : Int) * 1099511627776 ≤ (1273019124977 : Int) * 161048813796287789451330920312904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23036287352724830412516171741080576893184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P00LogArgument / pow2z q11EdgeS001G034082P00LogK)) = N3.frac (1273019124977) 1099511627776 := root129_rup_cert (1273019124977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P00LogUp = N3.frac (1273019124977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273019124977 : Int) * 1099511627776 = (1273019124977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P00LogArgument / pow2z q11EdgeS001G034082P00LogK)) = q11EdgeS001G034082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P00LogY_exact : logCoordinate q11EdgeS001G034082P00LogDown = q11EdgeS001G034082P00LogY := by
  have hBridge1 : q11EdgeS001G034082P00LogDown = N3.frac (79563695311) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((79563695311 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (10844218575 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P00LogDown - (1 : Rat)) = N3.frac (10844218575) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((79563695311 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148283172047 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P00LogDown + (1 : Rat)) = N3.frac (148283172047) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10844218575 : Int) * 68719476736 * (148283172047 : Int) = (10844218575 : Int) * 68719476736 * (148283172047 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P00LogDown - (1 : Rat)) / (q11EdgeS001G034082P00LogDown + (1 : Rat))) = N3.frac (10844218575) (148283172047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P00LogDown = ((q11EdgeS001G034082P00LogDown - (1 : Rat)) / (q11EdgeS001G034082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P00LogDown = N3.frac (10844218575) (148283172047) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt23 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10844218575 : Int) * 148283172047 = (10844218575 : Int) * 148283172047 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P00LogDown = q11EdgeS001G034082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P00LogH0 : Rat := ((396447281284237236791707296808501132440522080623899008951751000028598007330238009742554862707481204660278224613148 : Rat) / 395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773)
def q11EdgeS001G034082P00LogH1 : Rat := ((18056035426335438477710597393705967796781368402857091142379068021626278920139472521746303597 : Rat) / 53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791)
def q11EdgeS001G034082P00LogH2 : Rat := ((821683872229710623539891052266232575115040499998163346100991951450208 : Rat) / 4092719081911012170469140297945868189403733724901187067927309889141665)
def q11EdgeS001G034082P00LogH3 : Rat := ((5340363792878425524939568696576179510126607991 : Rat) / 37227013467765008162051732135073936612346983437)
def q11EdgeS001G034082P00LogH4 : Rat := ((242925263924043599147924 : Rat) / 2176802012119700014850691)
def q11EdgeS001G034082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P00LogP1 : Rat := ((117597076502375030625 : Rat) / 21987899112320202170209)
def q11EdgeS001G034082P00LogP2 : Rat := ((13829072401905445566201576395469687890625 : Rat) / 483467707373571534572100417338622553407103681)
def q11EdgeS001G034082P00LogP3 : Rat := ((1626258485203757898485060335372642349167469377811926025390625 : Rat) / 10630439173794836806413351423236021271178529155587498877733272439329)
def q11EdgeS001G034082P00LogP4 : Rat := ((191243243497142849382151908739919937743669404100401150446255290308349761962890625 : Rat) / 233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761)
def q11EdgeS001G034082P00LogP5 : Rat := ((22489646336095843750350942113991756634377043316893596004330245820015804277357435367131137847900390625 : Rat) / 5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049)
def q11EdgeS001G034082P00LogP6 : Rat := ((2644716660697221247635713313468458667320552355784742357355892119336865733249745317855055906099982171487867832183837890625 : Rat) / 113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241)
theorem q11EdgeS001G034082P00LogH6_exact : hsum (q11EdgeS001G034082P00LogY ^ 2) 6 0 = q11EdgeS001G034082P00LogH6 := by
  have hBridge1 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt2 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge6 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge8 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P00LogH5_exact : hsum (q11EdgeS001G034082P00LogY ^ 2) 5 1 = q11EdgeS001G034082P00LogH5 := by
  have hBridge1 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt2 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge6 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge8 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117597076502375030625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21987899112320202170209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH6)) = q11EdgeS001G034082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 5 0 q11EdgeS001G034082P00LogH6 q11EdgeS001G034082P00LogH5 q11EdgeS001G034082P00LogH6_exact hBridge32
theorem q11EdgeS001G034082P00LogH4_exact : hsum (q11EdgeS001G034082P00LogY ^ 2) 4 2 = q11EdgeS001G034082P00LogH4 := by
  have hBridge1 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt2 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge6 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge8 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogH4 = N3.frac (242925263924043599147924) (2176802012119700014850691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (241866890235522223872299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117597076502375030625 : Int) * (1 : Int) * (241866890235522223872299 : Int) = (117597076502375030625 : Int) * 21987899112320202170209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH5) = N3.frac (117597076502375030625) (241866890235522223872299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241866890235522223872299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2176802012119700014850691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 241866890235522223872299 + (117597076502375030625 : Int) * 9) * (2176802012119700014850691 : Int) = (242925263924043599147924 : Int) * 9 * 241866890235522223872299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH5)) = N3.frac (242925263924043599147924) (2176802012119700014850691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2176802012119700014850691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2176802012119700014850691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (242925263924043599147924 : Int) * 2176802012119700014850691 = (242925263924043599147924 : Int) * 2176802012119700014850691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH5)) = q11EdgeS001G034082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 4 1 q11EdgeS001G034082P00LogH5 q11EdgeS001G034082P00LogH4 q11EdgeS001G034082P00LogH5_exact hBridge32
theorem q11EdgeS001G034082P00LogH3_exact : hsum (q11EdgeS001G034082P00LogY ^ 2) 3 3 = q11EdgeS001G034082P00LogH3 := by
  have hBridge1 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt2 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge6 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge8 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogH3 = N3.frac (5340363792878425524939568696576179510126607991) (37227013467765008162051732135073936612346983437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P00LogH4 = N3.frac (242925263924043599147924) (2176802012119700014850691) := rfl
  have hInt19 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2176802012119700014850691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5318144781109286880293104590724848087478140491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117597076502375030625 : Int) * (242925263924043599147924 : Int) * (5318144781109286880293104590724848087478140491 : Int) = (3174144538448377806637729407333060378352500 : Int) * 21987899112320202170209 * 2176802012119700014850691 := rfl
  have hBridge23 : ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH4) = N3.frac (3174144538448377806637729407333060378352500) (5318144781109286880293104590724848087478140491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5318144781109286880293104590724848087478140491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37227013467765008162051732135073936612346983437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5318144781109286880293104590724848087478140491 + (3174144538448377806637729407333060378352500 : Int) * 7) * (37227013467765008162051732135073936612346983437 : Int) = (5340363792878425524939568696576179510126607991 : Int) * 7 * 5318144781109286880293104590724848087478140491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH4)) = N3.frac (5340363792878425524939568696576179510126607991) (37227013467765008162051732135073936612346983437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37227013467765008162051732135073936612346983437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37227013467765008162051732135073936612346983437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5340363792878425524939568696576179510126607991 : Int) * 37227013467765008162051732135073936612346983437 = (5340363792878425524939568696576179510126607991 : Int) * 37227013467765008162051732135073936612346983437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH4)) = q11EdgeS001G034082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 3 2 q11EdgeS001G034082P00LogH4 q11EdgeS001G034082P00LogH3 q11EdgeS001G034082P00LogH4_exact hBridge32
theorem q11EdgeS001G034082P00LogH2_exact : hsum (q11EdgeS001G034082P00LogY ^ 2) 2 4 = q11EdgeS001G034082P00LogH2 := by
  have hBridge1 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt2 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge6 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge8 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogH2 = N3.frac (821683872229710623539891052266232575115040499998163346100991951450208) (4092719081911012170469140297945868189403733724901187067927309889141665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P00LogH3 = N3.frac (5340363792878425524939568696576179510126607991) (37227013467765008162051732135073936612346983437) := rfl
  have hInt19 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37227013467765008162051732135073936612346983437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (818543816382202434093828059589173637880746744980237413585461977828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117597076502375030625 : Int) * (5340363792878425524939568696576179510126607991 : Int) * (818543816382202434093828059589173637880746744980237413585461977828333 : Int) = (628011169501637889212598535411787446858751003585186503105994724375 : Int) * 21987899112320202170209 * 37227013467765008162051732135073936612346983437 := rfl
  have hBridge23 : ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH3) = N3.frac (628011169501637889212598535411787446858751003585186503105994724375) (818543816382202434093828059589173637880746744980237413585461977828333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (818543816382202434093828059589173637880746744980237413585461977828333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4092719081911012170469140297945868189403733724901187067927309889141665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 818543816382202434093828059589173637880746744980237413585461977828333 + (628011169501637889212598535411787446858751003585186503105994724375 : Int) * 5) * (4092719081911012170469140297945868189403733724901187067927309889141665 : Int) = (821683872229710623539891052266232575115040499998163346100991951450208 : Int) * 5 * 818543816382202434093828059589173637880746744980237413585461977828333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH3)) = N3.frac (821683872229710623539891052266232575115040499998163346100991951450208) (4092719081911012170469140297945868189403733724901187067927309889141665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4092719081911012170469140297945868189403733724901187067927309889141665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4092719081911012170469140297945868189403733724901187067927309889141665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (821683872229710623539891052266232575115040499998163346100991951450208 : Int) * 4092719081911012170469140297945868189403733724901187067927309889141665 = (821683872229710623539891052266232575115040499998163346100991951450208 : Int) * 4092719081911012170469140297945868189403733724901187067927309889141665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH3)) = q11EdgeS001G034082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 2 3 q11EdgeS001G034082P00LogH3 q11EdgeS001G034082P00LogH2 q11EdgeS001G034082P00LogH3_exact hBridge32
theorem q11EdgeS001G034082P00LogH1_exact : hsum (q11EdgeS001G034082P00LogY ^ 2) 1 5 = q11EdgeS001G034082P00LogH1 := by
  have hBridge1 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt2 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge6 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge8 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogH1 = N3.frac (18056035426335438477710597393705967796781368402857091142379068021626278920139472521746303597) (53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P00LogH2 = N3.frac (821683872229710623539891052266232575115040499998163346100991951450208) (4092719081911012170469140297945868189403733724901187067927309889141665) := rfl
  have hInt19 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4092719081911012170469140297945868189403733724901187067927309889141665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17998058853625419459632658942521480154184833687658199283005140855047488884332781667448731597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117597076502375030625 : Int) * (821683872229710623539891052266232575115040499998163346100991951450208 : Int) * (17998058853625419459632658942521480154184833687658199283005140855047488884332781667448731597 : Int) = (19325524236673006025979483728162547532178238399630619791309055526263345268896951432524000 : Int) * 21987899112320202170209 * 4092719081911012170469140297945868189403733724901187067927309889141665 := rfl
  have hBridge23 : ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH2) = N3.frac (19325524236673006025979483728162547532178238399630619791309055526263345268896951432524000) (17998058853625419459632658942521480154184833687658199283005140855047488884332781667448731597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17998058853625419459632658942521480154184833687658199283005140855047488884332781667448731597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17998058853625419459632658942521480154184833687658199283005140855047488884332781667448731597 + (19325524236673006025979483728162547532178238399630619791309055526263345268896951432524000 : Int) * 3) * (53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791 : Int) = (18056035426335438477710597393705967796781368402857091142379068021626278920139472521746303597 : Int) * 3 * 17998058853625419459632658942521480154184833687658199283005140855047488884332781667448731597 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH2)) = N3.frac (18056035426335438477710597393705967796781368402857091142379068021626278920139472521746303597) (53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18056035426335438477710597393705967796781368402857091142379068021626278920139472521746303597 : Int) * 53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791 = (18056035426335438477710597393705967796781368402857091142379068021626278920139472521746303597 : Int) * 53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH2)) = q11EdgeS001G034082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 1 4 q11EdgeS001G034082P00LogH2 q11EdgeS001G034082P00LogH1 q11EdgeS001G034082P00LogH2_exact hBridge32
theorem q11EdgeS001G034082P00LogH0_exact : hsum (q11EdgeS001G034082P00LogY ^ 2) 0 6 = q11EdgeS001G034082P00LogH0 := by
  have hBridge1 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt2 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge6 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge8 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P00LogH0 = N3.frac (396447281284237236791707296808501132440522080623899008951751000028598007330238009742554862707481204660278224613148) (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P00LogH1 = N3.frac (18056035426335438477710597393705967796781368402857091142379068021626278920139472521746303597) (53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791) := rfl
  have hInt19 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (117597076502375030625 : Int) * (18056035426335438477710597393705967796781368402857091142379068021626278920139472521746303597 : Int) * (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 : Int) = (707778993120120770142669421491902454067243963202695897341338861033151899497433171849857051399709206674474219375 : Int) * 21987899112320202170209 * 53994176560876258378897976827564440462554501062974597849015422565142466652998345002346194791 := rfl
  have hBridge23 : ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH1) = N3.frac (707778993120120770142669421491902454067243963202695897341338861033151899497433171849857051399709206674474219375) (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 + (707778993120120770142669421491902454067243963202695897341338861033151899497433171849857051399709206674474219375 : Int) * 1) * (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 : Int) = (396447281284237236791707296808501132440522080623899008951751000028598007330238009742554862707481204660278224613148 : Int) * 1 * 395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH1)) = N3.frac (396447281284237236791707296808501132440522080623899008951751000028598007330238009742554862707481204660278224613148) (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (396447281284237236791707296808501132440522080623899008951751000028598007330238009742554862707481204660278224613148 : Int) * 395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 = (396447281284237236791707296808501132440522080623899008951751000028598007330238009742554862707481204660278224613148 : Int) * 395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P00LogY ^ 2) * q11EdgeS001G034082P00LogH1)) = q11EdgeS001G034082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 0 5 q11EdgeS001G034082P00LogH1 q11EdgeS001G034082P00LogH0 q11EdgeS001G034082P00LogH1_exact hBridge32
theorem q11EdgeS001G034082P00LogP0_exact : (q11EdgeS001G034082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P00LogP0 := by
  have hBridge1 : q11EdgeS001G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P00LogP1_exact : (q11EdgeS001G034082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P00LogP1 := by
  have hBridge1 : q11EdgeS001G034082P00LogP1 = N3.frac (117597076502375030625) (21987899112320202170209) := rfl
  have hBridge2 : q11EdgeS001G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt4 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge8 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge10 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (117597076502375030625 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 1 * 21987899112320202170209 := rfl
  have hBridge15 : (q11EdgeS001G034082P00LogP0 * (q11EdgeS001G034082P00LogY ^ 2)) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117597076502375030625 : Int) * 21987899112320202170209 = (117597076502375030625 : Int) * 21987899112320202170209 := rfl
  have hBridge19 : (q11EdgeS001G034082P00LogP0 * (q11EdgeS001G034082P00LogY ^ 2)) = q11EdgeS001G034082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 0 q11EdgeS001G034082P00LogP0 q11EdgeS001G034082P00LogP1 q11EdgeS001G034082P00LogP0_exact hBridge19
theorem q11EdgeS001G034082P00LogP2_exact : (q11EdgeS001G034082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P00LogP2 := by
  have hBridge1 : q11EdgeS001G034082P00LogP2 = N3.frac (13829072401905445566201576395469687890625) (483467707373571534572100417338622553407103681) := rfl
  have hBridge2 : q11EdgeS001G034082P00LogP1 = N3.frac (117597076502375030625) (21987899112320202170209) := rfl
  have hBridge3 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt4 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge8 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge10 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge9.trans hBridge8
  have hInt11 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (483467707373571534572100417338622553407103681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117597076502375030625 : Int) * (117597076502375030625 : Int) * (483467707373571534572100417338622553407103681 : Int) = (13829072401905445566201576395469687890625 : Int) * 21987899112320202170209 * 21987899112320202170209 := rfl
  have hBridge15 : (q11EdgeS001G034082P00LogP1 * (q11EdgeS001G034082P00LogY ^ 2)) = N3.frac (13829072401905445566201576395469687890625) (483467707373571534572100417338622553407103681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (483467707373571534572100417338622553407103681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (483467707373571534572100417338622553407103681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13829072401905445566201576395469687890625 : Int) * 483467707373571534572100417338622553407103681 = (13829072401905445566201576395469687890625 : Int) * 483467707373571534572100417338622553407103681 := rfl
  have hBridge19 : (q11EdgeS001G034082P00LogP1 * (q11EdgeS001G034082P00LogY ^ 2)) = q11EdgeS001G034082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 1 q11EdgeS001G034082P00LogP1 q11EdgeS001G034082P00LogP2 q11EdgeS001G034082P00LogP1_exact hBridge19
theorem q11EdgeS001G034082P00LogP3_exact : (q11EdgeS001G034082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P00LogP3 := by
  have hBridge1 : q11EdgeS001G034082P00LogP3 = N3.frac (1626258485203757898485060335372642349167469377811926025390625) (10630439173794836806413351423236021271178529155587498877733272439329) := rfl
  have hBridge2 : q11EdgeS001G034082P00LogP2 = N3.frac (13829072401905445566201576395469687890625) (483467707373571534572100417338622553407103681) := rfl
  have hBridge3 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt4 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge8 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge10 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge9.trans hBridge8
  have hInt11 : (483467707373571534572100417338622553407103681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10630439173794836806413351423236021271178529155587498877733272439329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13829072401905445566201576395469687890625 : Int) * (117597076502375030625 : Int) * (10630439173794836806413351423236021271178529155587498877733272439329 : Int) = (1626258485203757898485060335372642349167469377811926025390625 : Int) * 483467707373571534572100417338622553407103681 * 21987899112320202170209 := rfl
  have hBridge15 : (q11EdgeS001G034082P00LogP2 * (q11EdgeS001G034082P00LogY ^ 2)) = N3.frac (1626258485203757898485060335372642349167469377811926025390625) (10630439173794836806413351423236021271178529155587498877733272439329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10630439173794836806413351423236021271178529155587498877733272439329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10630439173794836806413351423236021271178529155587498877733272439329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1626258485203757898485060335372642349167469377811926025390625 : Int) * 10630439173794836806413351423236021271178529155587498877733272439329 = (1626258485203757898485060335372642349167469377811926025390625 : Int) * 10630439173794836806413351423236021271178529155587498877733272439329 := rfl
  have hBridge19 : (q11EdgeS001G034082P00LogP2 * (q11EdgeS001G034082P00LogY ^ 2)) = q11EdgeS001G034082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 2 q11EdgeS001G034082P00LogP2 q11EdgeS001G034082P00LogP3 q11EdgeS001G034082P00LogP2_exact hBridge19
theorem q11EdgeS001G034082P00LogP4_exact : (q11EdgeS001G034082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P00LogP4 := by
  have hBridge1 : q11EdgeS001G034082P00LogP4 = N3.frac (191243243497142849382151908739919937743669404100401150446255290308349761962890625) (233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761) := rfl
  have hBridge2 : q11EdgeS001G034082P00LogP3 = N3.frac (1626258485203757898485060335372642349167469377811926025390625) (10630439173794836806413351423236021271178529155587498877733272439329) := rfl
  have hBridge3 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt4 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge8 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge10 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge9.trans hBridge8
  have hInt11 : (10630439173794836806413351423236021271178529155587498877733272439329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1626258485203757898485060335372642349167469377811926025390625 : Int) * (117597076502375030625 : Int) * (233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761 : Int) = (191243243497142849382151908739919937743669404100401150446255290308349761962890625 : Int) * 10630439173794836806413351423236021271178529155587498877733272439329 * 21987899112320202170209 := rfl
  have hBridge15 : (q11EdgeS001G034082P00LogP3 * (q11EdgeS001G034082P00LogY ^ 2)) = N3.frac (191243243497142849382151908739919937743669404100401150446255290308349761962890625) (233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191243243497142849382151908739919937743669404100401150446255290308349761962890625 : Int) * 233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761 = (191243243497142849382151908739919937743669404100401150446255290308349761962890625 : Int) * 233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761 := rfl
  have hBridge19 : (q11EdgeS001G034082P00LogP3 * (q11EdgeS001G034082P00LogY ^ 2)) = q11EdgeS001G034082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 3 q11EdgeS001G034082P00LogP3 q11EdgeS001G034082P00LogP4 q11EdgeS001G034082P00LogP3_exact hBridge19
theorem q11EdgeS001G034082P00LogP5_exact : (q11EdgeS001G034082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P00LogP5 := by
  have hBridge1 : q11EdgeS001G034082P00LogP5 = N3.frac (22489646336095843750350942113991756634377043316893596004330245820015804277357435367131137847900390625) (5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049) := rfl
  have hBridge2 : q11EdgeS001G034082P00LogP4 = N3.frac (191243243497142849382151908739919937743669404100401150446255290308349761962890625) (233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761) := rfl
  have hBridge3 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt4 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge8 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge10 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge9.trans hBridge8
  have hInt11 : (233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191243243497142849382151908739919937743669404100401150446255290308349761962890625 : Int) * (117597076502375030625 : Int) * (5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049 : Int) = (22489646336095843750350942113991756634377043316893596004330245820015804277357435367131137847900390625 : Int) * 233741024073057395579644921331447794210192645294262328350716115000616738757568593083749761 * 21987899112320202170209 := rfl
  have hBridge15 : (q11EdgeS001G034082P00LogP4 * (q11EdgeS001G034082P00LogY ^ 2)) = N3.frac (22489646336095843750350942113991756634377043316893596004330245820015804277357435367131137847900390625) (5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22489646336095843750350942113991756634377043316893596004330245820015804277357435367131137847900390625 : Int) * 5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049 = (22489646336095843750350942113991756634377043316893596004330245820015804277357435367131137847900390625 : Int) * 5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049 := rfl
  have hBridge19 : (q11EdgeS001G034082P00LogP4 * (q11EdgeS001G034082P00LogY ^ 2)) = q11EdgeS001G034082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 4 q11EdgeS001G034082P00LogP4 q11EdgeS001G034082P00LogP5 q11EdgeS001G034082P00LogP4_exact hBridge19
theorem q11EdgeS001G034082P00LogP6_exact : (q11EdgeS001G034082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P00LogP6 := by
  have hBridge1 : q11EdgeS001G034082P00LogP6 = N3.frac (2644716660697221247635713313468458667320552355784742357355892119336865733249745317855055906099982171487867832183837890625) (113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241) := rfl
  have hBridge2 : q11EdgeS001G034082P00LogP5 = N3.frac (22489646336095843750350942113991756634377043316893596004330245820015804277357435367131137847900390625) (5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049) := rfl
  have hBridge3 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hInt4 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge8 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge10 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge9.trans hBridge8
  have hInt11 : (5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22489646336095843750350942113991756634377043316893596004330245820015804277357435367131137847900390625 : Int) * (117597076502375030625 : Int) * (113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241 : Int) = (2644716660697221247635713313468458667320552355784742357355892119336865733249745317855055906099982171487867832183837890625 : Int) * 5139474055728793714565774381649470519304608268320731338368956638539803317282345150268896177351707733163685070049 * 21987899112320202170209 := rfl
  have hBridge15 : (q11EdgeS001G034082P00LogP5 * (q11EdgeS001G034082P00LogY ^ 2)) = N3.frac (2644716660697221247635713313468458667320552355784742357355892119336865733249745317855055906099982171487867832183837890625) (113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2644716660697221247635713313468458667320552355784742357355892119336865733249745317855055906099982171487867832183837890625 : Int) * 113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241 = (2644716660697221247635713313468458667320552355784742357355892119336865733249745317855055906099982171487867832183837890625 : Int) * 113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241 := rfl
  have hBridge19 : (q11EdgeS001G034082P00LogP5 * (q11EdgeS001G034082P00LogY ^ 2)) = q11EdgeS001G034082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00LogY ^ 2) 5 q11EdgeS001G034082P00LogP5 q11EdgeS001G034082P00LogP6 q11EdgeS001G034082P00LogP5_exact hBridge19
def q11EdgeS001G034082P00LogPositive : QI := ⟨((842676485455 : Rat) / 549755813888), ((52667280341 : Rat) / 34359738368)⟩
theorem q11EdgeS001G034082P00LogPositive_exact : logPos q11EdgeS001G034082P00LogArgument q11EdgeS001G034082P00LogK = q11EdgeS001G034082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P00LogArgument q11EdgeS001G034082P00LogK q11EdgeS001G034082P00LogDown q11EdgeS001G034082P00LogUp q11EdgeS001G034082P00LogY q11EdgeS001G034082P00LogH0 q11EdgeS001G034082P00LogP6 q11EdgeS001G034082P00LogPositive
    q11EdgeS001G034082P00LogDown_exact q11EdgeS001G034082P00LogUp_exact q11EdgeS001G034082P00LogY_exact q11EdgeS001G034082P00LogH0_exact q11EdgeS001G034082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P00LogDown = N3.frac (79563695311) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G034082P00LogUp = N3.frac (1273019124977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P00LogY = N3.frac (10844218575) (148283172047) := rfl
  have hBridge7 : q11EdgeS001G034082P00LogH0 = N3.frac (396447281284237236791707296808501132440522080623899008951751000028598007330238009742554862707481204660278224613148) (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773) := rfl
  have hBridge8 : q11EdgeS001G034082P00LogP6 = N3.frac (2644716660697221247635713313468458667320552355784742357355892119336865733249745317855055906099982171487867832183837890625) (113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (79563695311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79563695310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (148283172047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148283172046 rfl
  have hInt15 : (0 : Int) * 148283172047 ≤ (10844218575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10844218575 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G034082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10844218575 : Int) * (396447281284237236791707296808501132440522080623899008951751000028598007330238009742554862707481204660278224613148 : Int) * (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 : Int) = (4299160971710775297923305674013786198320044629399333221798669473284948042298553184421244410129042471040365688017921730824100 : Int) * 148283172047 * 395739502291117116021564627387009229986454836660696313054409661167564855430740576570705005656081495453603750393773 := rfl
  have hBridge21 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0) = N3.frac (4299160971710775297923305674013786198320044629399333221798669473284948042298553184421244410129042471040365688017921730824100) (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4299160971710775297923305674013786198320044629399333221798669473284948042298553184421244410129042471040365688017921730824100 : Int) * (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 : Int) = (8598321943421550595846611348027572396640089258798666443597338946569896084597106368842488820258084942080731376035843461648200 : Int) * 1 * 58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) = N3.frac (8598321943421550595846611348027572396640089258798666443597338946569896084597106368842488820258084942080731376035843461648200) (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16756923287570189869106864838518224933191619894265842978516457971113917281546576722349769193662693686822412228200684663580578037067205426425053327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10844218575 : Int) * (2644716660697221247635713313468458667320552355784742357355892119336865733249745317855055906099982171487867832183837890625 : Int) * (16756923287570189869106864838518224933191619894265842978516457971113917281546576722349769193662693686822412228200684663580578037067205426425053327 : Int) = (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375 : Int) * 148283172047 * 113006237027751852575709182748396381377766790485914368123164256759527623362742593773896793132328895753612244872809364737345501985970241 := rfl
  have hBridge31 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) = N3.frac (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375) (16756923287570189869106864838518224933191619894265842978516457971113917281546576722349769193662693686822412228200684663580578037067205426425053327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (148283172047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10844218575 : Int) * (10844218575 : Int) * (21987899112320202170209 : Int) = (117597076502375030625 : Int) * 148283172047 * 148283172047 := rfl
  have hBridge36 : (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) = N3.frac (117597076502375030625) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G034082P00LogY ^ 2) = (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogY) := pow_two q11EdgeS001G034082P00LogY
  have hBridge38 : (q11EdgeS001G034082P00LogY ^ 2) = N3.frac (117597076502375030625) (21987899112320202170209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 21987899112320202170209 - (117597076502375030625 : Int) * 1) * (21987899112320202170209 : Int) = (21870302035817827139584 : Int) * 1 * 21987899112320202170209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2)) = N3.frac (21870302035817827139584) (21987899112320202170209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16756923287570189869106864838518224933191619894265842978516457971113917281546576722349769193662693686822412228200684663580578037067205426425053327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21987899112320202170209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16667302847721587899415826519923956913490807297611890041096120579620295918294645037593143169735105518815188918867294751796032336755781099115773952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21870302035817827139584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375 : Int) * 21987899112320202170209 * (16667302847721587899415826519923956913490807297611890041096120579620295918294645037593143169735105518815188918867294751796032336755781099115773952 : Int) = (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375 : Int) * 16756923287570189869106864838518224933191619894265842978516457971113917281546576722349769193662693686822412228200684663580578037067205426425053327 * (21870302035817827139584 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))) = N3.frac (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375) (16667302847721587899415826519923956913490807297611890041096120579620295918294645037593143169735105518815188918867294751796032336755781099115773952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16667302847721587899415826519923956913490807297611890041096120579620295918294645037593143169735105518815188918867294751796032336755781099115773952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375 : Int) * (8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976 : Int) = (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375 : Int) * 1 * 16667302847721587899415826519923956913490807297611890041096120579620295918294645037593143169735105518815188918867294751796032336755781099115773952 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2)))) = N3.frac (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375) (8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G034082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G034082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G034082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G034082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1273019124977 : Int) * 68719476736 - (79563695311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS001G034082P00LogUp - q11EdgeS001G034082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273019124976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (79563695311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1273019124976 : Int) = (1 : Int) * 1099511627776 * (79563695311 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G034082P00LogUp - q11EdgeS001G034082P00LogDown) / q11EdgeS001G034082P00LogDown) = N3.frac (1) (1273019124976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8598321943421550595846611348027572396640089258798666443597338946569896084597106368842488820258084942080731376035843461648200 : Int) * 8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976 - (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375 : Int) * 58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331) * (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) = (94023948951912508598518805713171291223421816278195806183270564092530107635128124658781615644421170376569198782268038420322639230951308663912502525 : Int) * 58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 * 8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) = N3.frac (94023948951912508598518805713171291223421816278195806183270564092530107635128124658781615644421170376569198782268038420322639230951308663912502525) (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G034082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((94023948951912508598518805713171291223421816278195806183270564092530107635128124658781615644421170376569198782268038420322639230951308663912502525 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152) * (305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 : Int) = (469015495842723322124667334824494319761020524190709513128540738458243024945342081928792022694326860254947685207207538705265404818167459892080093650708268547378209 : Int) * 641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) + ((q11EdgeS001G034082P00LogK : Rat) * L2.lo)) = N3.frac (469015495842723322124667334824494319761020524190709513128540738458243024945342081928792022694326860254947685207207538705265404818167459892080093650708268547378209) (305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8598321943421550595846611348027572396640089258798666443597338946569896084597106368842488820258084942080731376035843461648200 : Int) * 8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976 + (28679885537544779104495877147289457156777279335860911773228053206208956066787883289903076414592882471217571732912957668304443359375 : Int) * 58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331) * (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) = (94023948951916925300891587609153383588502498854597949884288286672943184755321880838015900978447815450337046086168605926369507826432227548189846275 : Int) * 58681508704027869994852127804957337702858474024153314351465599858928994353867187208257827613784840502199773225804285756463331 * 8333651423860793949707913259961978456745403648805945020548060289810147959147322518796571584867552759407594459433647375898016168377890549557886976 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) = N3.frac (94023948951916925300891587609153383588502498854597949884288286672943184755321880838015900978447815450337046086168605926369507826432227548189846275) (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273019124976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((94023948951916925300891587609153383588502498854597949884288286672943184755321880838015900978447815450337046086168605926369507826432227548189846275 : Int) * 1273019124976 + (1 : Int) * 641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152) * (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) = (94023948952420995622419065699354242743059106918815959707588694671402289157448125326687957418821769271811469303643654410496399487673524802726292227 : Int) * 641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 * 1273019124976 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) + ((q11EdgeS001G034082P00LogUp - q11EdgeS001G034082P00LogDown) / q11EdgeS001G034082P00LogDown)) = N3.frac (94023948952420995622419065699354242743059106918815959707588694671402289157448125326687957418821769271811469303643654410496399487673524802726292227) (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G034082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((94023948952420995622419065699354242743059106918815959707588694671402289157448125326687957418821769271811469303643654410496399487673524802726292227 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152) * (305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 : Int) = (469015495842965787632739063676507675868680965247273032704926676502213274624661655308564735668927311992893691288524114287351266884186040249966448188638850186015711 : Int) * 641691159637281134127509321017072341169396080958057766582200642315381392854343833947336012034801562474384773376390847944147244965097572315957297152 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) + ((q11EdgeS001G034082P00LogUp - q11EdgeS001G034082P00LogDown) / q11EdgeS001G034082P00LogDown)) + ((q11EdgeS001G034082P00LogK : Rat) * L2.hi)) = N3.frac (469015495842965787632739063676507675868680965247273032704926676502213274624661655308564735668927311992893691288524114287351266884186040249966448188638850186015711) (305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1685352970910 : Int) * 305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 ≤ (469015495842723322124667334824494319761020524190709513128540738458243024945342081928792022694326860254947685207207538705265404818167459892080093650708268547378209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220810557173868497978160679284265226732992626167549342218675732883339054218575697455385669184266929166951515584296212782262986749469928204610725830357554701533184 rfl
  have hInt114 : (469015495842723322124667334824494319761020524190709513128540738458243024945342081928792022694326860254947685207207538705265404818167459892080093650708268547378209 : Int) * 1099511627776 < ((1685352970910 : Int)+1) * 305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85171631831640465667540405337675548742221416952862419342813678621111454306482969702424547736014272421862634928585470540713719261871916504765274169642445298466815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) + ((q11EdgeS001G034082P00LogK : Rat) * L2.lo))) = N3.frac (1685352970910) 1099511627776 := root129_rdn_cert (1685352970910 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1685352970912 : Int)-1) * 305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 < (469015495842965787632739063676507675868680965247273032704926676502213274624661655308564735668927311992893691288524114287351266884186040249966448188638850186015711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181422013627840991376168583488807500442035281218882290579601008004694676585290505908153085877927060844520404500775435063585945498414400313932877819134793519988735 rfl
  have hInt118 : (469015495842965787632739063676507675868680965247273032704926676502213274624661655308564735668927311992893691288524114287351266884186040249966448188638850186015711 : Int) * 1099511627776 ≤ (1685352970912 : Int) * 305982189005508963645701084621940775475214043120411761561489411504450508525058667157810216920281201588814150512881683322976706011341844709376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124560175377667972269532501133133275033178761901529470981888403499755831939768161249657131042354140744293746012106248259390760512927444395443122180865206480011264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) + ((q11EdgeS001G034082P00LogUp - q11EdgeS001G034082P00LogDown) / q11EdgeS001G034082P00LogDown)) + ((q11EdgeS001G034082P00LogK : Rat) * L2.hi))) = N3.frac (1685352970912) 1099511627776 := root129_rup_cert (1685352970912 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G034082P00LogPositive.lo = N3.frac (842676485455) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G034082P00LogPositive.hi = N3.frac (52667280341) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1685352970910 : Int) * 549755813888 = (842676485455 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) + ((q11EdgeS001G034082P00LogK : Rat) * L2.lo))) = q11EdgeS001G034082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1685352970912 : Int) * 34359738368 = (52667280341 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P00LogY * q11EdgeS001G034082P00LogP6) / ((1 : Rat) - (q11EdgeS001G034082P00LogY ^ 2))))) + ((q11EdgeS001G034082P00LogUp - q11EdgeS001G034082P00LogDown) / q11EdgeS001G034082P00LogDown)) + ((q11EdgeS001G034082P00LogK : Rat) * L2.hi))) = q11EdgeS001G034082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G034082P00LogValue : QI := ⟨((842676485455 : Rat) / 549755813888), ((52667280341 : Rat) / 34359738368)⟩
theorem q11EdgeS001G034082P00LogValue_exact : logI q11EdgeS001G034082P00LogArgument = q11EdgeS001G034082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P00LogArgument q11EdgeS001G034082P00LogK q11EdgeS001G034082P00LogPositive q11EdgeS001G034082P00LogValue q11EdgeS001G034082P00LogK_exact q11EdgeS001G034082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P00LogArgument = N3.frac (186462984872842799605541744562637883293041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (186462984872842799605541744562637883293041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186462984872842799605541744562637883293040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P00LogPositive.lo = N3.frac (842676485455) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G034082P00LogPositive.hi = N3.frac (52667280341) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G034082P00LogValue.lo = N3.frac (842676485455) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G034082P00LogValue.hi = N3.frac (52667280341) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (842676485455 : Int) * 549755813888 = (842676485455 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G034082P00LogPositive.lo = q11EdgeS001G034082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52667280341 : Int) * 34359738368 = (52667280341 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G034082P00LogPositive.hi = q11EdgeS001G034082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P00AtanMagnitude : Rat := ((47890899328034811631 : Rat) / 2910999910000000000)
def q11EdgeS001G034082P00AtanReduced : Rat := ((2910999910000000000 : Rat) / 47890899328034811631)
def q11EdgeS001G034082P00AtanRatio : Rat := ((2910999910000000000 : Rat) / 47890899328034811631)
def q11EdgeS001G034082P00AtanDown : Rat := ((16708175741 : Rat) / 274877906944)
def q11EdgeS001G034082P00AtanUp : Rat := ((66832702965 : Rat) / 1099511627776)
def q11EdgeS001G034082P00AtanIndex : Nat := 0
theorem q11EdgeS001G034082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P00AtanArgument = q11EdgeS001G034082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P00AtanArgument = N3.frac (47890899328034811631) (2910999910000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2910999910000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910999909999999999 rfl
  have hInt5 : (0 : Int) * 2910999910000000000 ≤ (47890899328034811631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47890899328034811631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P00AtanMagnitude = N3.frac (47890899328034811631) (2910999910000000000) := rfl
  have hInt8 : (2910999910000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2910999910000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47890899328034811631 : Int) * 2910999910000000000 = (47890899328034811631 : Int) * 2910999910000000000 := rfl
  have hBridge11 : q11EdgeS001G034082P00AtanArgument = q11EdgeS001G034082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P00AtanMagnitude = q11EdgeS001G034082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P00AtanMagnitude = N3.frac (47890899328034811631) (2910999910000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2910999910000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910999909999999999 rfl
  have hInt5 : (1 : Int) * 2910999910000000000 < (47890899328034811631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44979899418034811630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2910999910000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2910999910000000000 * (47890899328034811631 : Int) = (2910999910000000000 : Int) * 1 * (47890899328034811631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P00AtanMagnitude) = N3.frac (2910999910000000000) (47890899328034811631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P00AtanReduced = N3.frac (2910999910000000000) (47890899328034811631) := rfl
  have hInt14 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2910999910000000000 : Int) * 47890899328034811631 = (2910999910000000000 : Int) * 47890899328034811631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P00AtanMagnitude) = q11EdgeS001G034082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P00AtanIndex_exact : atIdx q11EdgeS001G034082P00AtanReduced = q11EdgeS001G034082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P00AtanReduced = N3.frac (2910999910000000000) (47890899328034811631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (47890899328034811631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47890899328034811630 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2910999910000000000 : Int) * 8 < (1 : Int) * 47890899328034811631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24602900048034811630 rfl
  have hBridge13 : q11EdgeS001G034082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P00AtanIndex]
theorem q11EdgeS001G034082P00AtanRatio_exact : (q11EdgeS001G034082P00AtanReduced - (q11EdgeS001G034082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P00AtanReduced * ((q11EdgeS001G034082P00AtanIndex : Rat) / 4)) = q11EdgeS001G034082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P00AtanReduced = N3.frac (2910999910000000000) (47890899328034811631) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2910999910000000000 : Int) * 1 - (0 : Int) * 47890899328034811631) * (47890899328034811631 : Int) = (2910999910000000000 : Int) * 47890899328034811631 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P00AtanReduced - ((q11EdgeS001G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2910999910000000000) (47890899328034811631) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2910999910000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 47890899328034811631 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P00AtanReduced * ((q11EdgeS001G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P00AtanReduced * ((q11EdgeS001G034082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2910999910000000000 : Int) * 1 * (47890899328034811631 : Int) = (2910999910000000000 : Int) * 47890899328034811631 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P00AtanReduced - ((q11EdgeS001G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P00AtanReduced * ((q11EdgeS001G034082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2910999910000000000) (47890899328034811631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P00AtanRatio = N3.frac (2910999910000000000) (47890899328034811631) := rfl
  have hInt35 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (47890899328034811631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2910999910000000000 : Int) * 47890899328034811631 = (2910999910000000000 : Int) * 47890899328034811631 := rfl
  have hBridge38 : ((q11EdgeS001G034082P00AtanReduced - ((q11EdgeS001G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P00AtanReduced * ((q11EdgeS001G034082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P00AtanDown_exact : rdn q11EdgeS001G034082P00AtanRatio = q11EdgeS001G034082P00AtanDown := by
  have hBridge1 : q11EdgeS001G034082P00AtanRatio = N3.frac (2910999910000000000) (47890899328034811631) := rfl
  have hInt2 : 0 < (47890899328034811631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66832702964 : Int) * 47890899328034811631 ≤ (2910999910000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30511736573684625716 rfl
  have hInt4 : (2910999910000000000 : Int) * 1099511627776 < ((66832702964 : Int)+1) * 47890899328034811631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17379162754350185914 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P00AtanRatio) = N3.frac (66832702964) 1099511627776 := root129_rdn_cert (66832702964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66832702964 : Int) * 274877906944 = (16708175741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P00AtanRatio) = q11EdgeS001G034082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P00AtanUp_exact : rup q11EdgeS001G034082P00AtanRatio = q11EdgeS001G034082P00AtanUp := by
  have hBridge1 : q11EdgeS001G034082P00AtanRatio = N3.frac (2910999910000000000) (47890899328034811631) := rfl
  have hInt2 : 0 < (47890899328034811631 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66832702965 : Int)-1) * 47890899328034811631 < (2910999910000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30511736573684625715 rfl
  have hInt4 : (2910999910000000000 : Int) * 1099511627776 ≤ (66832702965 : Int) * 47890899328034811631 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17379162754350185915 rfl
  have hBridge5 : (rup q11EdgeS001G034082P00AtanRatio) = N3.frac (66832702965) 1099511627776 := root129_rup_cert (66832702965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P00AtanUp = N3.frac (66832702965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66832702965 : Int) * 1099511627776 = (66832702965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P00AtanRatio) = q11EdgeS001G034082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P00AtanH0 : Rat := ((8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G034082P00AtanH1 : Rat := ((37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G034082P00AtanH2 : Rat := ((298145247632171160965876495379597053545016620302620410440432377766439933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G034082P00AtanH3 : Rat := ((563570837323282086821926712812126767286149791215 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G034082P00AtanH4 : Rat := ((828624032755728289518767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G034082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P00AtanP1 : Rat := ((279163136592140899081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G034082P00AtanP2 : Rat := ((77932056831962317033253800396455026644561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G034082P00AtanP3 : Rat := ((21755757426287583656539102148175294462676199825788161158548441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G034082P00AtanP4 : Rat := ((6073405482060204454011875032759017330777140242650682502916393315339572442630882721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G034082P00AtanP5 : Rat := ((1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G034082P00AtanP6 : Rat := ((473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G034082P00AtanH6_exact : hsum (-q11EdgeS001G034082P00AtanDown ^ 2) 6 0 = q11EdgeS001G034082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge8 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (-279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P00AtanH5_exact : hsum (-q11EdgeS001G034082P00AtanDown ^ 2) 5 1 = q11EdgeS001G034082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge8 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (-279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-279163136592140899081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH6)) = q11EdgeS001G034082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P00AtanDown ^ 2) 5 0 q11EdgeS001G034082P00AtanH6 q11EdgeS001G034082P00AtanH5 q11EdgeS001G034082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da98ae4040b20c5e : q11EdgeS001G034082P00AtanH4 = N3.frac (828624032755728289518767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanH4_exact : hsum (-q11EdgeS001G034082P00AtanDown ^ 2) 4 2 = q11EdgeS001G034082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge8 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (-279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P00AtanH4 = N3.frac (828624032755728289518767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_da98ae4040b20c5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-279163136592140899081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-279163136592140899081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH5) = N3.frac (-279163136592140899081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-279163136592140899081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828624032755728289518767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH5)) = N3.frac (828624032755728289518767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828624032755728289518767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828624032755728289518767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH5)) = q11EdgeS001G034082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P00AtanDown ^ 2) 4 1 q11EdgeS001G034082P00AtanH5 q11EdgeS001G034082P00AtanH4 q11EdgeS001G034082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_992a59b2da3ee8fa : q11EdgeS001G034082P00AtanH3 = N3.frac (563570837323282086821926712812126767286149791215) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanH3_exact : hsum (-q11EdgeS001G034082P00AtanDown ^ 2) 3 3 = q11EdgeS001G034082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge8 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (-279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P00AtanH3 = N3.frac (563570837323282086821926712812126767286149791215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_992a59b2da3ee8fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P00AtanH4 = N3.frac (828624032755728289518767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_da98ae4040b20c5e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-279163136592140899081 : Int) * (828624032755728289518767 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-231321284039718011022075869981900960202553127 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH4) = N3.frac (-231321284039718011022075869981900960202553127) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-231321284039718011022075869981900960202553127 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563570837323282086821926712812126767286149791215 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH4)) = N3.frac (563570837323282086821926712812126767286149791215) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563570837323282086821926712812126767286149791215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563570837323282086821926712812126767286149791215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH4)) = q11EdgeS001G034082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P00AtanDown ^ 2) 3 2 q11EdgeS001G034082P00AtanH4 q11EdgeS001G034082P00AtanH3 q11EdgeS001G034082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8267309c34504c54 : q11EdgeS001G034082P00AtanH2 = N3.frac (298145247632171160965876495379597053545016620302620410440432377766439933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanH2_exact : hsum (-q11EdgeS001G034082P00AtanDown ^ 2) 2 4 = q11EdgeS001G034082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge8 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (-279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P00AtanH2 = N3.frac (298145247632171160965876495379597053545016620302620410440432377766439933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8267309c34504c54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P00AtanH3 = N3.frac (563570837323282086821926712812126767286149791215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_992a59b2da3ee8fa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-279163136592140899081 : Int) * (563570837323282086821926712812126767286149791215 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-157328202639026615478273581055322272854407410901891446008890535373415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH3) = N3.frac (-157328202639026615478273581055322272854407410901891446008890535373415) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-157328202639026615478273581055322272854407410901891446008890535373415 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298145247632171160965876495379597053545016620302620410440432377766439933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH3)) = N3.frac (298145247632171160965876495379597053545016620302620410440432377766439933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298145247632171160965876495379597053545016620302620410440432377766439933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298145247632171160965876495379597053545016620302620410440432377766439933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH3)) = q11EdgeS001G034082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P00AtanDown ^ 2) 2 3 q11EdgeS001G034082P00AtanH3 q11EdgeS001G034082P00AtanH2 q11EdgeS001G034082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1f1c1fec46cb6d5b : q11EdgeS001G034082P00AtanH1 = N3.frac (37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanH1_exact : hsum (-q11EdgeS001G034082P00AtanDown ^ 2) 1 5 = q11EdgeS001G034082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge8 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (-279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P00AtanH1 = N3.frac (37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1f1c1fec46cb6d5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P00AtanH2 = N3.frac (298145247632171160965876495379597053545016620302620410440432377766439933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8267309c34504c54
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-279163136592140899081 : Int) * (298145247632171160965876495379597053545016620302620410440432377766439933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-83231162489037470773636089073271504219266698565445422649239891911674914616912264555201401573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH2) = N3.frac (-83231162489037470773636089073271504219266698565445422649239891911674914616912264555201401573) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-83231162489037470773636089073271504219266698565445422649239891911674914616912264555201401573 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH2)) = N3.frac (37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH2)) = q11EdgeS001G034082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P00AtanDown ^ 2) 1 4 q11EdgeS001G034082P00AtanH2 q11EdgeS001G034082P00AtanH1 q11EdgeS001G034082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_47edbc9e58a4e463 : q11EdgeS001G034082P00AtanH0 = N3.frac (8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanH0_exact : hsum (-q11EdgeS001G034082P00AtanDown ^ 2) 0 6 = q11EdgeS001G034082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge8 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (-279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P00AtanH0 = N3.frac (8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47edbc9e58a4e463
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P00AtanH1 = N3.frac (37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1f1c1fec46cb6d5b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-279163136592140899081 : Int) * (37561193680172265403467240232732036912011869216381056489106635612157291505009550065713982106907 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10485700641901789626589000455604488118164753501697985426823423958455361715670497112059879915415205377328657640052467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH1) = N3.frac (-10485700641901789626589000455604488118164753501697985426823423958455361715670497112059879915415205377328657640052467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10485700641901789626589000455604488118164753501697985426823423958455361715670497112059879915415205377328657640052467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH1)) = N3.frac (8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P00AtanDown ^ 2)) * q11EdgeS001G034082P00AtanH1)) = q11EdgeS001G034082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P00AtanDown ^ 2) 0 5 q11EdgeS001G034082P00AtanH1 q11EdgeS001G034082P00AtanH0 q11EdgeS001G034082P00AtanH1_exact hBridge33
theorem q11EdgeS001G034082P00AtanP0_exact : (q11EdgeS001G034082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a833cc5805b8b0a3 : q11EdgeS001G034082P00AtanP1 = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanP1_exact : (q11EdgeS001G034082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P00AtanP1 = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a833cc5805b8b0a3
  have hBridge2 : q11EdgeS001G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge10 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (279163136592140899081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P00AtanP0 * (q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279163136592140899081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (279163136592140899081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P00AtanP0 * (q11EdgeS001G034082P00AtanDown ^ 2)) = q11EdgeS001G034082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00AtanDown ^ 2) 0 q11EdgeS001G034082P00AtanP0 q11EdgeS001G034082P00AtanP1 q11EdgeS001G034082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dbe8d3dca7b05291 : q11EdgeS001G034082P00AtanP2 = N3.frac (77932056831962317033253800396455026644561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanP2_exact : (q11EdgeS001G034082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P00AtanP2 = N3.frac (77932056831962317033253800396455026644561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dbe8d3dca7b05291
  have hBridge2 : q11EdgeS001G034082P00AtanP1 = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a833cc5805b8b0a3
  have hBridge3 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge10 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279163136592140899081 : Int) * (279163136592140899081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (77932056831962317033253800396455026644561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P00AtanP1 * (q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (77932056831962317033253800396455026644561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77932056831962317033253800396455026644561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (77932056831962317033253800396455026644561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P00AtanP1 * (q11EdgeS001G034082P00AtanDown ^ 2)) = q11EdgeS001G034082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00AtanDown ^ 2) 1 q11EdgeS001G034082P00AtanP1 q11EdgeS001G034082P00AtanP2 q11EdgeS001G034082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe780095ea4f1c5b : q11EdgeS001G034082P00AtanP3 = N3.frac (21755757426287583656539102148175294462676199825788161158548441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanP3_exact : (q11EdgeS001G034082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P00AtanP3 = N3.frac (21755757426287583656539102148175294462676199825788161158548441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fe780095ea4f1c5b
  have hBridge2 : q11EdgeS001G034082P00AtanP2 = N3.frac (77932056831962317033253800396455026644561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dbe8d3dca7b05291
  have hBridge3 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge10 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77932056831962317033253800396455026644561 : Int) * (279163136592140899081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (21755757426287583656539102148175294462676199825788161158548441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P00AtanP2 * (q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (21755757426287583656539102148175294462676199825788161158548441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21755757426287583656539102148175294462676199825788161158548441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (21755757426287583656539102148175294462676199825788161158548441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P00AtanP2 * (q11EdgeS001G034082P00AtanDown ^ 2)) = q11EdgeS001G034082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00AtanDown ^ 2) 2 q11EdgeS001G034082P00AtanP2 q11EdgeS001G034082P00AtanP3 q11EdgeS001G034082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_736b9fdfdba74403 : q11EdgeS001G034082P00AtanP4 = N3.frac (6073405482060204454011875032759017330777140242650682502916393315339572442630882721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanP4_exact : (q11EdgeS001G034082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P00AtanP4 = N3.frac (6073405482060204454011875032759017330777140242650682502916393315339572442630882721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_736b9fdfdba74403
  have hBridge2 : q11EdgeS001G034082P00AtanP3 = N3.frac (21755757426287583656539102148175294462676199825788161158548441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fe780095ea4f1c5b
  have hBridge3 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge10 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21755757426287583656539102148175294462676199825788161158548441 : Int) * (279163136592140899081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6073405482060204454011875032759017330777140242650682502916393315339572442630882721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P00AtanP3 * (q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (6073405482060204454011875032759017330777140242650682502916393315339572442630882721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6073405482060204454011875032759017330777140242650682502916393315339572442630882721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6073405482060204454011875032759017330777140242650682502916393315339572442630882721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P00AtanP3 * (q11EdgeS001G034082P00AtanDown ^ 2)) = q11EdgeS001G034082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00AtanDown ^ 2) 3 q11EdgeS001G034082P00AtanP3 q11EdgeS001G034082P00AtanP4 q11EdgeS001G034082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b619575520285ad : q11EdgeS001G034082P00AtanP5 = N3.frac (1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanP5_exact : (q11EdgeS001G034082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P00AtanP5 = N3.frac (1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3b619575520285ad
  have hBridge2 : q11EdgeS001G034082P00AtanP4 = N3.frac (6073405482060204454011875032759017330777140242650682502916393315339572442630882721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_736b9fdfdba74403
  have hBridge3 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge10 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6073405482060204454011875032759017330777140242650682502916393315339572442630882721 : Int) * (279163136592140899081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P00AtanP4 * (q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P00AtanP4 * (q11EdgeS001G034082P00AtanDown ^ 2)) = q11EdgeS001G034082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00AtanDown ^ 2) 4 q11EdgeS001G034082P00AtanP4 q11EdgeS001G034082P00AtanP5 q11EdgeS001G034082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a19edb44206d53fe : q11EdgeS001G034082P00AtanP6 = N3.frac (473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanP6_exact : (q11EdgeS001G034082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P00AtanP6 = N3.frac (473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a19edb44206d53fe
  have hBridge2 : q11EdgeS001G034082P00AtanP5 = N3.frac (1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3b619575520285ad
  have hBridge3 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16708175741 : Int) * (16708175741 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (279163136592140899081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P00AtanDown ^ 2) = (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanDown) := pow_two q11EdgeS001G034082P00AtanDown
  have hBridge10 : (q11EdgeS001G034082P00AtanDown ^ 2) = N3.frac (279163136592140899081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1695470924167830198813726496954382409686636637506602075779671143614820490303010085840155243429607679401 : Int) * (279163136592140899081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P00AtanP5 * (q11EdgeS001G034082P00AtanDown ^ 2)) = N3.frac (473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P00AtanP5 * (q11EdgeS001G034082P00AtanDown ^ 2)) = q11EdgeS001G034082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P00AtanDown ^ 2) 5 q11EdgeS001G034082P00AtanP5 q11EdgeS001G034082P00AtanP6 q11EdgeS001G034082P00AtanP5_exact hBridge19
def q11EdgeS001G034082P00AtanSeries : QI := ⟨((139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Rat) / (45045 * 2 ^ 494)), ((139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G034082P00AtanShifted : QI := ⟨((139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Rat) / (45045 * 2 ^ 494)), ((139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G034082P00AtanPositive : QI := ⟨((66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G034082P00AtanValue : QI := ⟨((1660358250011 : Rat) / 1099511627776), ((1660358250013 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e6f4b925907db5f9 : q11EdgeS001G034082P00AtanSeries.lo = N3.frac (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0512a8a37e833881 : q11EdgeS001G034082P00AtanSeries.hi = N3.frac (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanSeries_exact : atser q11EdgeS001G034082P00AtanRatio = q11EdgeS001G034082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P00AtanRatio q11EdgeS001G034082P00AtanDown q11EdgeS001G034082P00AtanUp q11EdgeS001G034082P00AtanH0 q11EdgeS001G034082P00AtanP6 q11EdgeS001G034082P00AtanSeries
    q11EdgeS001G034082P00AtanDown_exact q11EdgeS001G034082P00AtanUp_exact q11EdgeS001G034082P00AtanH0_exact q11EdgeS001G034082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P00AtanDown = N3.frac (16708175741) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G034082P00AtanUp = N3.frac (66832702965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P00AtanH0 = N3.frac (8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47edbc9e58a4e463
  have hBridge7 : q11EdgeS001G034082P00AtanP6 = N3.frac (473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a19edb44206d53fe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16708175741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16708175741 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16708175741 : Int) * (8522511266264777614782590621231746876544416282258475308600728866398508759424194175922342155908099338084856716510767373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (142395615991404349026070323606798392701731938036236465842810186700477994092787326258619163509245345186007560390266117586852898393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanH0) = N3.frac (142395615991404349026070323606798392701731938036236465842810186700477994092787326258619163509245345186007560390266117586852898393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16708175741 : Int) * (473312981191467346018776314398582829981958869333774558182876680725695029192637163287212566832653188128290070751610143530481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (7908196470243663986944571346739790644683692648262360904994133198495659962120707067450460824663677204551405355943226236825510738261421 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanP6) = N3.frac (7908196470243663986944571346739790644683692648262360904994133198495659962120707067450460824663677204551405355943226236825510738261421) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7908196470243663986944571346739790644683692648262360904994133198495659962120707067450460824663677204551405355943226236825510738261421 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (7908196470243663986944571346739790644683692648262360904994133198495659962120707067450460824663677204551405355943226236825510738261421 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanP6) / (13 : Rat)) = N3.frac (7908196470243663986944571346739790644683692648262360904994133198495659962120707067450460824663677204551405355943226236825510738261421) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((142395615991404349026070323606798392701731938036236465842810186700477994092787326258619163509245345186007560390266117586852898393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (7908196470243663986944571346739790644683692648262360904994133198495659962120707067450460824663677204551405355943226236825510738261421 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanH0) - ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanP6) / (13 : Rat))) = N3.frac (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((142395615991404349026070323606798392701731938036236465842810186700477994092787326258619163509245345186007560390266117586852898393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (7908196470243663986944571346739790644683692648262360904994133198495659962120707067450460824663677204551405355943226236825510738261421 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (139868411127200058282276913314075939562392117413362468868126632273807783630732080425085733510172159081069280610526489325854164821617528346926979753853589 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanH0) + ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanP6) / (13 : Rat))) = N3.frac (139868411127200058282276913314075939562392117413362468868126632273807783630732080425085733510172159081069280610526489325854164821617528346926979753853589) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66832702965 : Int) * 274877906944 - (16708175741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G034082P00AtanUp - q11EdgeS001G034082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((139868411127200058282276913314075939562392117413362468868126632273807783630732080425085733510172159081069280610526489325854164821617528346926979753853589 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanH0) + ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P00AtanUp - q11EdgeS001G034082P00AtanDown)) = N3.frac (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P00AtanSeries.lo = N3.frac (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6f4b925907db5f9
  have hBridge52 : q11EdgeS001G034082P00AtanSeries.hi = N3.frac (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0512a8a37e833881
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanH0) - ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanP6) / (13 : Rat))) = q11EdgeS001G034082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanH0) + ((q11EdgeS001G034082P00AtanDown * q11EdgeS001G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P00AtanUp - q11EdgeS001G034082P00AtanDown)) = q11EdgeS001G034082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14bb5731c6ac0753 : q11EdgeS001G034082P00AtanShifted.lo = N3.frac (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_322950244aba5a27 : q11EdgeS001G034082P00AtanShifted.hi = N3.frac (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanShifted_exact : atanS q11EdgeS001G034082P00AtanReduced = q11EdgeS001G034082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P00AtanReduced q11EdgeS001G034082P00AtanRatio q11EdgeS001G034082P00AtanIndex q11EdgeS001G034082P00AtanSeries q11EdgeS001G034082P00AtanShifted
    q11EdgeS001G034082P00AtanIndex_exact q11EdgeS001G034082P00AtanRatio_exact q11EdgeS001G034082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P00AtanSeries.lo = N3.frac (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6f4b925907db5f9
  have hBridge5 : q11EdgeS001G034082P00AtanSeries.hi = N3.frac (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0512a8a37e833881
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P00AtanSeries.lo) = N3.frac (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P00AtanSeries.hi) = N3.frac (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P00AtanShifted.lo = N3.frac (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14bb5731c6ac0753
  have hBridge17 : q11EdgeS001G034082P00AtanShifted.hi = N3.frac (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_322950244aba5a27
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P00AtanSeries.lo) = q11EdgeS001G034082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P00AtanSeries.hi) = q11EdgeS001G034082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e23377088c406935 : q11EdgeS001G034082P00AtanPositive.lo = N3.frac (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47aae629414d8170 : q11EdgeS001G034082P00AtanPositive.hi = N3.frac (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P00AtanPositive_exact : atanP q11EdgeS001G034082P00AtanMagnitude = q11EdgeS001G034082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P00AtanMagnitude q11EdgeS001G034082P00AtanReduced q11EdgeS001G034082P00AtanShifted q11EdgeS001G034082P00AtanPositive
    q11EdgeS001G034082P00AtanReduced_exact q11EdgeS001G034082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P00AtanMagnitude = N3.frac (47890899328034811631) (2910999910000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2910999910000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910999909999999999 rfl
  have hInt7 : (1 : Int) * 2910999910000000000 < (47890899328034811631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44979899418034811630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P00AtanShifted.lo = N3.frac (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14bb5731c6ac0753
  have hBridge24 : q11EdgeS001G034082P00AtanShifted.hi = N3.frac (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_322950244aba5a27
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (139868411129295447103774232506702774181676287925359894474024887763432086096145961816002086115370768737350975318410300384142437460658556579270080373342869 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P00AtanShifted.hi) = N3.frac (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (139868411127200003478475374525484510036512684506613301210136579815646712021389014850162196013672181649375765691243461784615048135059707146137563602206059 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P00AtanShifted.lo) = N3.frac (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P00AtanPositive.lo = N3.frac (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e23377088c406935
  have hBridge46 : q11EdgeS001G034082P00AtanPositive.hi = N3.frac (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_47aae629414d8170
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P00AtanShifted.hi) = q11EdgeS001G034082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P00AtanShifted.lo) = q11EdgeS001G034082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P00AtanValue_exact : atanI q11EdgeS001G034082P00AtanArgument = q11EdgeS001G034082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P00AtanArgument q11EdgeS001G034082P00AtanMagnitude q11EdgeS001G034082P00AtanPositive q11EdgeS001G034082P00AtanValue
    q11EdgeS001G034082P00AtanMagnitude_exact q11EdgeS001G034082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P00AtanArgument = N3.frac (47890899328034811631) (2910999910000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2910999910000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910999909999999999 rfl
  have hInt7 : (0 : Int) * 2910999910000000000 ≤ (47890899328034811631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47890899328034811631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P00AtanPositive.lo = N3.frac (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e23377088c406935
  have hBridge10 : q11EdgeS001G034082P00AtanPositive.hi = N3.frac (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_47aae629414d8170
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660358250011 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26353793640223430972044998602069221942016831139302163307967497030228889378662031684026582897638084693049359628848372052170189007569658816676726516891384978296052645888 rfl
  have hInt13 : (66358492217162269558038751899667086309691383156805107692641088500579153904823563983995296348814709280632825446009716904019467877481929461061284713712992020080938696063 : Int) * 1099511627776 < ((1660358250011 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17589694937584028422512516152941145633747419903305219657798354609247632488568075302948163481266601507230141656265303362931515387578322686955098788708615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P00AtanPositive.lo) = N3.frac (1660358250011) 1099511627776 := root129_rdn_cert (1660358250011 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660358250013 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26354943200825360989471649272765049152238071187116921590775317386822306037461241056490959033963437797463023330614326447455373140631852889781588159786226466087675887615 rfl
  have hInt17 : (66358492217202236973596963795628066205868493610728982186462603617711314928439108691827991803413360332229823995316937909627329566295781556877876700714382142748023603841 : Int) * 1099511627776 ≤ (1660358250013 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17588545376982098405085865482245318423526179855490461374990534252654215829768865930483787344941248402816477954499348967646331254516128613850237145813773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G034082P00AtanPositive.hi) = N3.frac (1660358250013) 1099511627776 := root129_rup_cert (1660358250013 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P00AtanValue.lo = N3.frac (1660358250011) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G034082P00AtanValue.hi = N3.frac (1660358250013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660358250011 : Int) * 1099511627776 = (1660358250011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P00AtanPositive.lo) = q11EdgeS001G034082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660358250013 : Int) * 1099511627776 = (1660358250013 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P00AtanPositive.hi) = q11EdgeS001G034082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P00 : EV := ⟨⟨((-167454230665 : Rat) / 549755813888), ((-167454230663 : Rat) / 549755813888)⟩, ⟨((842676485455 : Rat) / 1099511627776), ((52667280341 : Rat) / 68719476736)⟩, ⟨((1660358250011 : Rat) / 1099511627776), ((1660358250013 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G034082P00AtU_exact : edge q11EdgeS001G034082P00U q11EdgeS001G034082Y = q11EdgeS001G034082P00 := by
  refine q11Edge082_exact q11EdgeS001G034082P00U q11EdgeS001G034082Y q11EdgeS001G034082P00LogArgument q11EdgeS001G034082P00AtanArgument q11EdgeS001G034082P00LogValue q11EdgeS001G034082P00AtanValue q11EdgeS001G034082P00
    q11EdgeS001G034082P00LogArgument_exact q11EdgeS001G034082P00AtanArgument_exact q11EdgeS001G034082P00LogValue_exact q11EdgeS001G034082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P00U = N3.frac (431018093952313304679) (200654437900266605000) := rfl
  have hBridge5 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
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
  have hInt17 : 0 < (200654437900266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200654437900266604999 rfl
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (431018093952313304679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431018093952313304679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P00LogValue.lo = N3.frac (842676485455) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G034082P00LogValue.hi = N3.frac (52667280341) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (842676485455 : Int) * (1099511627776 : Int) = (842676485455 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.lo) = N3.frac (842676485455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (52667280341 : Int) * (68719476736 : Int) = (52667280341 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.hi) = N3.frac (52667280341) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P00AtanValue.lo = N3.frac (1660358250011) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G034082P00AtanValue.hi = N3.frac (1660358250013) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((842676485455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256835142321 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.lo) - (1 : Rat)) = N3.frac (-256835142321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (431018093952313304679 : Int) * (-256835142321 : Int) * (220621887636200442407923220480000 : Int) = (-110700593503168536994412800219959 : Int) * 200654437900266605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.lo) - (1 : Rat))) = N3.frac (-110700593503168536994412800219959) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (1660358250011 : Int) * (344721699431563191262380032 : Int) = (67968319448668760142328125 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P00AtanValue.lo) = N3.frac (67968319448668760142328125) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-110700593503168536994412800219959 : Int) * 344721699431563191262380032 + (67968319448668760142328125 : Int) * 220621887636200442407923220480000) * (220621887636200442407923220480000 : Int) = (-67200869056020530503322800219959 : Int) * 220621887636200442407923220480000 * 344721699431563191262380032 := rfl
  have hBridge57 : ((q11EdgeS001G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P00AtanValue.lo)) = N3.frac (-67200869056020530503322800219959) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((52667280341 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16052196395 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.hi) - (1 : Rat)) = N3.frac (-16052196395) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757773595452505530099040256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (431018093952313304679 : Int) * (-16052196395 : Int) * (2757773595452505530099040256000 : Int) = (-1383757418784218986255756086441 : Int) * 200654437900266605000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1383757418784218986255756086441) (2757773595452505530099040256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (1660358250013 : Int) * (344721699431563191262380032 : Int) = (67968319448750632014796875 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P00AtanValue.hi) = N3.frac (67968319448750632014796875) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757773595452505530099040256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757773595452505530099040256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1383757418784218986255756086441 : Int) * 344721699431563191262380032 + (67968319448750632014796875 : Int) * 2757773595452505530099040256000) * (2757773595452505530099040256000 : Int) = (-840010863194213930137381086441 : Int) * 2757773595452505530099040256000 * 344721699431563191262380032 := rfl
  have hBridge77 : ((q11EdgeS001G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P00AtanValue.hi)) = N3.frac (-840010863194213930137381086441) (2757773595452505530099040256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220621887636200442407923220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-334908461330 : Int) * 220621887636200442407923220480000 ≤ (-67200869056020530503322800219959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213078947719333325113573104418816 rfl
  have hInt80 : (-67200869056020530503322800219959 : Int) * 1099511627776 < ((-334908461330 : Int)+1) * 220621887636200442407923220480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7542939916867117294350116061183 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P00AtanValue.lo))) = N3.frac (-334908461330) 1099511627776 := root129_rdn_cert (-334908461330 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757773595452505530099040256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-334908461326 : Int)-1) * 2757773595452505530099040256000 < (-840010863194213930137381086441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034186242301836398012907126783 rfl
  have hInt84 : (-840010863194213930137381086441 : Int) * 1099511627776 ≤ (-334908461326 : Int) * 2757773595452505530099040256000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1723587353150669132086133129216 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P00AtanValue.hi))) = N3.frac (-334908461326) 1099511627776 := root129_rup_cert (-334908461326 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P00.g.lo = N3.frac (-167454230665) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-334908461330 : Int) * 549755813888 = (-167454230665 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P00AtanValue.lo))) = q11EdgeS001G034082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P00.g.hi = N3.frac (-167454230663) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-334908461326 : Int) * 549755813888 = (-167454230663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P00AtanValue.hi))) = q11EdgeS001G034082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P00.l.lo = N3.frac (842676485455) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842676485455 : Int) * 1099511627776 = (842676485455 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.lo) = q11EdgeS001G034082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P00.l.hi = N3.frac (52667280341) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (52667280341 : Int) * 68719476736 = (52667280341 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P00LogValue.hi) = q11EdgeS001G034082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P00.a.lo = N3.frac (1660358250011) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1660358250011 : Int) * 1099511627776 = (1660358250011 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G034082P00AtanValue.lo = q11EdgeS001G034082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P00.a.hi = N3.frac (1660358250013) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1660358250013 : Int) * 1099511627776 = (1660358250013 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G034082P00AtanValue.hi = q11EdgeS001G034082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P00_exact : edge (q11EdgeS001G034082X - pinnedEdge 0) q11EdgeS001G034082Y = q11EdgeS001G034082P00 := by
  rw [q11EdgeS001G034082P00U_exact]
  exact q11EdgeS001G034082P00AtU_exact

end Li2Lean.P0.Q11Data
end
