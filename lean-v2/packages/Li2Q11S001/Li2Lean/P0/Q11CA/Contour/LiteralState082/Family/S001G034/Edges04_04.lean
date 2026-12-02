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
def q11EdgeS001G034082P04U : Rat := ((330690875002180002179 : Rat) / 200654437900266605000)
def q11EdgeS001G034082P04LogArgument : Rat := ((110042842368265059312255585659500444748041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082P04AtanArgument : Rat := ((330690875002180002179 : Rat) / 26198999190000000000)
theorem q11EdgeS001G034082P04U_exact : q11EdgeS001G034082X - pinnedEdge 4 = q11EdgeS001G034082P04U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (24 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (330690875002180002179 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 4) = N3.frac (330690875002180002179) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P04U = N3.frac (330690875002180002179) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330690875002180002179 : Int) * 200654437900266605000 = (330690875002180002179 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 4) = q11EdgeS001G034082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P04LogArgument_exact : q11EdgeS001G034082P04U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P04LogArgument := by
  have hBridge1 : q11EdgeS001G034082P04U = N3.frac (330690875002180002179) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330690875002180002179 : Int) * (330690875002180002179 : Int) * (40262203449071947362832730078226025000000 : Int) = (109356454809707438656155585659500444748041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082P04U * q11EdgeS001G034082P04U) = N3.frac (109356454809707438656155585659500444748041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04U ^ 2) = (q11EdgeS001G034082P04U * q11EdgeS001G034082P04U) := pow_two q11EdgeS001G034082P04U
  have hBridge8 : (q11EdgeS001G034082P04U ^ 2) = N3.frac (109356454809707438656155585659500444748041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((109356454809707438656155585659500444748041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (110042842368265059312255585659500444748041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P04U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (110042842368265059312255585659500444748041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P04LogArgument = N3.frac (110042842368265059312255585659500444748041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110042842368265059312255585659500444748041 : Int) * 40262203449071947362832730078226025000000 = (110042842368265059312255585659500444748041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082P04U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P04AtanArgument_exact : q11EdgeS001G034082P04U / q11EdgeS001G034082Y = q11EdgeS001G034082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P04U = N3.frac (330690875002180002179) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (330690875002180002179 : Int) * 40130887580053321 * (26198999190000000000 : Int) = (330690875002180002179 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P04U / q11EdgeS001G034082Y) = N3.frac (330690875002180002179) (26198999190000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P04AtanArgument = N3.frac (330690875002180002179) (26198999190000000000) := rfl
  have hInt10 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330690875002180002179 : Int) * 26198999190000000000 = (330690875002180002179 : Int) * 26198999190000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P04U / q11EdgeS001G034082Y) = q11EdgeS001G034082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P04LogK : Int := 2
def q11EdgeS001G034082P04LogDown : Rat := ((187820980927 : Rat) / 274877906944)
def q11EdgeS001G034082P04LogUp : Rat := ((751283923709 : Rat) / 1099511627776)
def q11EdgeS001G034082P04LogY : Rat := ((-87056926017 : Rat) / 462698887871)
theorem q11EdgeS001G034082P04LogK_exact : logRed q11EdgeS001G034082P04LogArgument = q11EdgeS001G034082P04LogK := by
  have hBridge1 : q11EdgeS001G034082P04LogArgument = N3.frac (110042842368265059312255585659500444748041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8242602862356235462731941032117787789561 : Int) * 110042842368265059312255585659500444748041 + (-22528311164931661417073641813918420444279 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P04LogArgument.num = (110042842368265059312255585659500444748041 : Int) ∧ q11EdgeS001G034082P04LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (8242602862356235462731941032117787789561) (-22528311164931661417073641813918420444279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 110042842368265059312255585659500444748041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (110042842368265059312255585659500444748041 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 110042842368265059312255585659500444748041 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161048813796287789451330920312904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110042842368265059312255585659500444748041 : Int) * 1 * (161048813796287789451330920312904100000000 : Int) = (110042842368265059312255585659500444748041 : Int) * 40262203449071947362832730078226025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P04LogArgument / pow2z (2 : Int)) = N3.frac (110042842368265059312255585659500444748041) (161048813796287789451330920312904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (161048813796287789451330920312904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161048813796287789451330920312904099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (110042842368265059312255585659500444748041 : Int) * 3 ≤ (4 : Int) * 161048813796287789451330920312904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314066728080355979868556924273115065755877 rfl
  have hBridge42 : (q11EdgeS001G034082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (161048813796287789451330920312904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161048813796287789451330920312904099999999 rfl
  have hInt45 : (2 : Int) * 161048813796287789451330920312904100000000 ≤ (110042842368265059312255585659500444748041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8030899512219599034104916352693134244123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 110042842368265059312255585659500444748041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G034082P04LogDown_exact : rdn (q11EdgeS001G034082P04LogArgument / pow2z q11EdgeS001G034082P04LogK) = q11EdgeS001G034082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogArgument = N3.frac (110042842368265059312255585659500444748041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161048813796287789451330920312904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110042842368265059312255585659500444748041 : Int) * 1 * (161048813796287789451330920312904100000000 : Int) = (110042842368265059312255585659500444748041 : Int) * 40262203449071947362832730078226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P04LogArgument / pow2z q11EdgeS001G034082P04LogK) = N3.frac (110042842368265059312255585659500444748041) (161048813796287789451330920312904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161048813796287789451330920312904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751283923708 : Int) * 161048813796287789451330920312904100000000 ≤ (110042842368265059312255585659500444748041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34720745677659739204265131594107297186816 rfl
  have hInt18 : (110042842368265059312255585659500444748041 : Int) * 1099511627776 < ((751283923708 : Int)+1) * 161048813796287789451330920312904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126328068118628050247065788718796802813183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P04LogArgument / pow2z q11EdgeS001G034082P04LogK)) = N3.frac (751283923708) 1099511627776 := root129_rdn_cert (751283923708 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P04LogDown = N3.frac (187820980927) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751283923708 : Int) * 274877906944 = (187820980927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P04LogArgument / pow2z q11EdgeS001G034082P04LogK)) = q11EdgeS001G034082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P04LogUp_exact : rup (q11EdgeS001G034082P04LogArgument / pow2z q11EdgeS001G034082P04LogK) = q11EdgeS001G034082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogArgument = N3.frac (110042842368265059312255585659500444748041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161048813796287789451330920312904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110042842368265059312255585659500444748041 : Int) * 1 * (161048813796287789451330920312904100000000 : Int) = (110042842368265059312255585659500444748041 : Int) * 40262203449071947362832730078226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P04LogArgument / pow2z q11EdgeS001G034082P04LogK) = N3.frac (110042842368265059312255585659500444748041) (161048813796287789451330920312904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161048813796287789451330920312904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751283923709 : Int)-1) * 161048813796287789451330920312904100000000 < (110042842368265059312255585659500444748041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34720745677659739204265131594107297186815 rfl
  have hInt18 : (110042842368265059312255585659500444748041 : Int) * 1099511627776 ≤ (751283923709 : Int) * 161048813796287789451330920312904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126328068118628050247065788718796802813184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P04LogArgument / pow2z q11EdgeS001G034082P04LogK)) = N3.frac (751283923709) 1099511627776 := root129_rup_cert (751283923709 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P04LogUp = N3.frac (751283923709) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751283923709 : Int) * 1099511627776 = (751283923709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P04LogArgument / pow2z q11EdgeS001G034082P04LogK)) = q11EdgeS001G034082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P04LogY_exact : logCoordinate q11EdgeS001G034082P04LogDown = q11EdgeS001G034082P04LogY := by
  have hBridge1 : q11EdgeS001G034082P04LogDown = N3.frac (187820980927) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187820980927 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-87056926017 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P04LogDown - (1 : Rat)) = N3.frac (-87056926017) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((187820980927 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (462698887871 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P04LogDown + (1 : Rat)) = N3.frac (462698887871) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-87056926017 : Int) * 274877906944 * (462698887871 : Int) = (-87056926017 : Int) * 274877906944 * (462698887871 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P04LogDown - (1 : Rat)) / (q11EdgeS001G034082P04LogDown + (1 : Rat))) = N3.frac (-87056926017) (462698887871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P04LogDown = ((q11EdgeS001G034082P04LogDown - (1 : Rat)) / (q11EdgeS001G034082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P04LogDown = N3.frac (-87056926017) (462698887871) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt23 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-87056926017 : Int) * 462698887871 = (-87056926017 : Int) * 462698887871 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P04LogDown = q11EdgeS001G034082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P04LogH0 : Rat := ((175246923214815199955279757655538176801336463325094639466119506394929435189755723261819938049027125999454895775917295372 : Rat) / 173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385)
def q11EdgeS001G034082P04LogH1 : Rat := ((826439631541137644811046373856879817090257444774478769651596411327374042872432923929596528089249 : Rat) / 2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955)
def q11EdgeS001G034082P04LogH2 : Rat := ((775228746740695617816234599372828786828272819450338735625493669672170592 : Rat) / 3777908744996308040175771839500653638167013527034246136642940453779427585)
def q11EdgeS001G034082P04LogH3 : Rat := ((518465108394985899376107278784002915950558702135 : Rat) / 3529267263466597394600668665920978110718566805837)
def q11EdgeS001G034082P04LogH4 : Rat := ((2423203044515427243397652 : Rat) / 21194935822868962860351459)
def q11EdgeS001G034082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P04LogP1 : Rat := ((7578908367529411484289 : Rat) / 214090260837060230912641)
def q11EdgeS001G034082P04LogP2 : Rat := ((57439852043407328945007858811823082093835521 : Rat) / 45834639785280485644164528128843871567773594881)
def q11EdgeS001G034082P04LogP3 : Rat := ((435331375281431169858082167703478118395034915062072368149641629569 : Rat) / 9812749987003397506950056725975723735498736433855184770501144035790721)
def q11EdgeS001G034082P04LogP4 : Rat := ((3299336602768525102517331304116144444392367698108422904159814029382443727396549001341441 : Rat) / 2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161)
def q11EdgeS001G034082P04LogP5 : Rat := ((25005369786018436951758846644491924925445173863688141027269892079794757746233937744951166119233339931896120449 : Rat) / 449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201)
def q11EdgeS001G034082P04LogP6 : Rat := ((189513406304422261363558433226360139972639476476330454669518567951797631917035441439482394288844298006207447889845916084065815125761 : Rat) / 96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841)
theorem q11EdgeS001G034082P04LogH6_exact : hsum (q11EdgeS001G034082P04LogY ^ 2) 6 0 = q11EdgeS001G034082P04LogH6 := by
  have hBridge1 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt2 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge6 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge8 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P04LogH5_exact : hsum (q11EdgeS001G034082P04LogY ^ 2) 5 1 = q11EdgeS001G034082P04LogH5 := by
  have hBridge1 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt2 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge6 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge8 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7578908367529411484289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214090260837060230912641 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH6)) = q11EdgeS001G034082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 5 0 q11EdgeS001G034082P04LogH6 q11EdgeS001G034082P04LogH5 q11EdgeS001G034082P04LogH6_exact hBridge32
theorem q11EdgeS001G034082P04LogH4_exact : hsum (q11EdgeS001G034082P04LogY ^ 2) 4 2 = q11EdgeS001G034082P04LogH4 := by
  have hBridge1 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt2 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge6 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge8 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogH4 = N3.frac (2423203044515427243397652) (21194935822868962860351459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2354992869207662540039051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7578908367529411484289 : Int) * (1 : Int) * (2354992869207662540039051 : Int) = (7578908367529411484289 : Int) * 214090260837060230912641 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH5) = N3.frac (7578908367529411484289) (2354992869207662540039051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2354992869207662540039051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21194935822868962860351459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2354992869207662540039051 + (7578908367529411484289 : Int) * 9) * (21194935822868962860351459 : Int) = (2423203044515427243397652 : Int) * 9 * 2354992869207662540039051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH5)) = N3.frac (2423203044515427243397652) (21194935822868962860351459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21194935822868962860351459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21194935822868962860351459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2423203044515427243397652 : Int) * 21194935822868962860351459 = (2423203044515427243397652 : Int) * 21194935822868962860351459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH5)) = q11EdgeS001G034082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 4 1 q11EdgeS001G034082P04LogH5 q11EdgeS001G034082P04LogH4 q11EdgeS001G034082P04LogH5_exact hBridge32
theorem q11EdgeS001G034082P04LogH3_exact : hsum (q11EdgeS001G034082P04LogY ^ 2) 3 3 = q11EdgeS001G034082P04LogH3 := by
  have hBridge1 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt2 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge6 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge8 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogH3 = N3.frac (518465108394985899376107278784002915950558702135) (3529267263466597394600668665920978110718566805837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P04LogH4 = N3.frac (2423203044515427243397652) (21194935822868962860351459) := rfl
  have hInt19 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21194935822868962860351459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504181037638085342085809809417282587245509543691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7578908367529411484289 : Int) * (2423203044515427243397652 : Int) * (504181037638085342085809809417282587245509543691 : Int) = (2040581536700079612899638480960046957864165492 : Int) * 214090260837060230912641 * 21194935822868962860351459 := rfl
  have hBridge23 : ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH4) = N3.frac (2040581536700079612899638480960046957864165492) (504181037638085342085809809417282587245509543691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504181037638085342085809809417282587245509543691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3529267263466597394600668665920978110718566805837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504181037638085342085809809417282587245509543691 + (2040581536700079612899638480960046957864165492 : Int) * 7) * (3529267263466597394600668665920978110718566805837 : Int) = (518465108394985899376107278784002915950558702135 : Int) * 7 * 504181037638085342085809809417282587245509543691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH4)) = N3.frac (518465108394985899376107278784002915950558702135) (3529267263466597394600668665920978110718566805837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3529267263466597394600668665920978110718566805837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3529267263466597394600668665920978110718566805837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (518465108394985899376107278784002915950558702135 : Int) * 3529267263466597394600668665920978110718566805837 = (518465108394985899376107278784002915950558702135 : Int) * 3529267263466597394600668665920978110718566805837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH4)) = q11EdgeS001G034082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 3 2 q11EdgeS001G034082P04LogH4 q11EdgeS001G034082P04LogH3 q11EdgeS001G034082P04LogH4_exact hBridge32
theorem q11EdgeS001G034082P04LogH2_exact : hsum (q11EdgeS001G034082P04LogY ^ 2) 2 4 = q11EdgeS001G034082P04LogH2 := by
  have hBridge1 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt2 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge6 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge8 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogH2 = N3.frac (775228746740695617816234599372828786828272819450338735625493669672170592) (3777908744996308040175771839500653638167013527034246136642940453779427585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P04LogH3 = N3.frac (518465108394985899376107278784002915950558702135) (3529267263466597394600668665920978110718566805837) := rfl
  have hInt19 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3529267263466597394600668665920978110718566805837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (755581748999261608035154367900130727633402705406849227328588090755885517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7578908367529411484289 : Int) * (518465108394985899376107278784002915950558702135 : Int) * (755581748999261608035154367900130727633402705406849227328588090755885517 : Int) = (3929399548286801956216046294539611838974022808697901659381115783257015 : Int) * 214090260837060230912641 * 3529267263466597394600668665920978110718566805837 := rfl
  have hBridge23 : ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH3) = N3.frac (3929399548286801956216046294539611838974022808697901659381115783257015) (755581748999261608035154367900130727633402705406849227328588090755885517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (755581748999261608035154367900130727633402705406849227328588090755885517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3777908744996308040175771839500653638167013527034246136642940453779427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 755581748999261608035154367900130727633402705406849227328588090755885517 + (3929399548286801956216046294539611838974022808697901659381115783257015 : Int) * 5) * (3777908744996308040175771839500653638167013527034246136642940453779427585 : Int) = (775228746740695617816234599372828786828272819450338735625493669672170592 : Int) * 5 * 755581748999261608035154367900130727633402705406849227328588090755885517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH3)) = N3.frac (775228746740695617816234599372828786828272819450338735625493669672170592) (3777908744996308040175771839500653638167013527034246136642940453779427585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3777908744996308040175771839500653638167013527034246136642940453779427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3777908744996308040175771839500653638167013527034246136642940453779427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (775228746740695617816234599372828786828272819450338735625493669672170592 : Int) * 3777908744996308040175771839500653638167013527034246136642940453779427585 = (775228746740695617816234599372828786828272819450338735625493669672170592 : Int) * 3777908744996308040175771839500653638167013527034246136642940453779427585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH3)) = q11EdgeS001G034082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 2 3 q11EdgeS001G034082P04LogH3 q11EdgeS001G034082P04LogH2 q11EdgeS001G034082P04LogH3_exact hBridge32
theorem q11EdgeS001G034082P04LogH1_exact : hsum (q11EdgeS001G034082P04LogY ^ 2) 1 5 = q11EdgeS001G034082P04LogH1 := by
  have hBridge1 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt2 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge6 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge8 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogH1 = N3.frac (826439631541137644811046373856879817090257444774478769651596411327374042872432923929596528089249) (2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P04LogH2 = N3.frac (775228746740695617816234599372828786828272819450338735625493669672170592) (3777908744996308040175771839500653638167013527034246136642940453779427585) := rfl
  have hInt19 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3777908744996308040175771839500653638167013527034246136642940453779427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (808813468634870453814816811021929590059118656314411942640661330255168226832683942246155120601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7578908367529411484289 : Int) * (775228746740695617816234599372828786828272819450338735625493669672170592 : Int) * (808813468634870453814816811021929590059118656314411942640661330255168226832683942246155120601985 : Int) = (5875387635422396998743187611650075677046262820022275670311693690735272013249660561147135829088 : Int) * 214090260837060230912641 * 3777908744996308040175771839500653638167013527034246136642940453779427585 := rfl
  have hBridge23 : ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH2) = N3.frac (5875387635422396998743187611650075677046262820022275670311693690735272013249660561147135829088) (808813468634870453814816811021929590059118656314411942640661330255168226832683942246155120601985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (808813468634870453814816811021929590059118656314411942640661330255168226832683942246155120601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 808813468634870453814816811021929590059118656314411942640661330255168226832683942246155120601985 + (5875387635422396998743187611650075677046262820022275670311693690735272013249660561147135829088 : Int) * 3) * (2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955 : Int) = (826439631541137644811046373856879817090257444774478769651596411327374042872432923929596528089249 : Int) * 3 * 808813468634870453814816811021929590059118656314411942640661330255168226832683942246155120601985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH2)) = N3.frac (826439631541137644811046373856879817090257444774478769651596411327374042872432923929596528089249) (2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (826439631541137644811046373856879817090257444774478769651596411327374042872432923929596528089249 : Int) * 2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955 = (826439631541137644811046373856879817090257444774478769651596411327374042872432923929596528089249 : Int) * 2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH2)) = q11EdgeS001G034082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 1 4 q11EdgeS001G034082P04LogH2 q11EdgeS001G034082P04LogH1 q11EdgeS001G034082P04LogH2_exact hBridge32
theorem q11EdgeS001G034082P04LogH0_exact : hsum (q11EdgeS001G034082P04LogY ^ 2) 0 6 = q11EdgeS001G034082P04LogH0 := by
  have hBridge1 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt2 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge6 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge8 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P04LogH0 = N3.frac (175246923214815199955279757655538176801336463325094639466119506394929435189755723261819938049027125999454895775917295372) (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P04LogH1 = N3.frac (826439631541137644811046373856879817090257444774478769651596411327374042872432923929596528089249) (2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955) := rfl
  have hInt19 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7578908367529411484289 : Int) * (826439631541137644811046373856879817090257444774478769651596411327374042872432923929596528089249 : Int) * (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 : Int) = (2087836746248350610988853812650662081995187897335125866098512989674592964394569821850026360335973231106337798051102987 : Int) * 214090260837060230912641 * 2426440405904611361444450433065788770177355968943235827921983990765504680498051826738465361805955 := rfl
  have hBridge23 : ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH1) = N3.frac (2087836746248350610988853812650662081995187897335125866098512989674592964394569821850026360335973231106337798051102987) (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 + (2087836746248350610988853812650662081995187897335125866098512989674592964394569821850026360335973231106337798051102987 : Int) * 1) * (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 : Int) = (175246923214815199955279757655538176801336463325094639466119506394929435189755723261819938049027125999454895775917295372 : Int) * 1 * 173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH1)) = N3.frac (175246923214815199955279757655538176801336463325094639466119506394929435189755723261819938049027125999454895775917295372) (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175246923214815199955279757655538176801336463325094639466119506394929435189755723261819938049027125999454895775917295372 : Int) * 173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 = (175246923214815199955279757655538176801336463325094639466119506394929435189755723261819938049027125999454895775917295372 : Int) * 173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P04LogY ^ 2) * q11EdgeS001G034082P04LogH1)) = q11EdgeS001G034082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 0 5 q11EdgeS001G034082P04LogH1 q11EdgeS001G034082P04LogH0 q11EdgeS001G034082P04LogH1_exact hBridge32
theorem q11EdgeS001G034082P04LogP0_exact : (q11EdgeS001G034082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P04LogP0 := by
  have hBridge1 : q11EdgeS001G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P04LogP1_exact : (q11EdgeS001G034082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P04LogP1 := by
  have hBridge1 : q11EdgeS001G034082P04LogP1 = N3.frac (7578908367529411484289) (214090260837060230912641) := rfl
  have hBridge2 : q11EdgeS001G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt4 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge8 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge10 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7578908367529411484289 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 1 * 214090260837060230912641 := rfl
  have hBridge15 : (q11EdgeS001G034082P04LogP0 * (q11EdgeS001G034082P04LogY ^ 2)) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7578908367529411484289 : Int) * 214090260837060230912641 = (7578908367529411484289 : Int) * 214090260837060230912641 := rfl
  have hBridge19 : (q11EdgeS001G034082P04LogP0 * (q11EdgeS001G034082P04LogY ^ 2)) = q11EdgeS001G034082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 0 q11EdgeS001G034082P04LogP0 q11EdgeS001G034082P04LogP1 q11EdgeS001G034082P04LogP0_exact hBridge19
theorem q11EdgeS001G034082P04LogP2_exact : (q11EdgeS001G034082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P04LogP2 := by
  have hBridge1 : q11EdgeS001G034082P04LogP2 = N3.frac (57439852043407328945007858811823082093835521) (45834639785280485644164528128843871567773594881) := rfl
  have hBridge2 : q11EdgeS001G034082P04LogP1 = N3.frac (7578908367529411484289) (214090260837060230912641) := rfl
  have hBridge3 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt4 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge8 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge10 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge9.trans hBridge8
  have hInt11 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45834639785280485644164528128843871567773594881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7578908367529411484289 : Int) * (7578908367529411484289 : Int) * (45834639785280485644164528128843871567773594881 : Int) = (57439852043407328945007858811823082093835521 : Int) * 214090260837060230912641 * 214090260837060230912641 := rfl
  have hBridge15 : (q11EdgeS001G034082P04LogP1 * (q11EdgeS001G034082P04LogY ^ 2)) = N3.frac (57439852043407328945007858811823082093835521) (45834639785280485644164528128843871567773594881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45834639785280485644164528128843871567773594881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45834639785280485644164528128843871567773594881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57439852043407328945007858811823082093835521 : Int) * 45834639785280485644164528128843871567773594881 = (57439852043407328945007858811823082093835521 : Int) * 45834639785280485644164528128843871567773594881 := rfl
  have hBridge19 : (q11EdgeS001G034082P04LogP1 * (q11EdgeS001G034082P04LogY ^ 2)) = q11EdgeS001G034082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 1 q11EdgeS001G034082P04LogP1 q11EdgeS001G034082P04LogP2 q11EdgeS001G034082P04LogP1_exact hBridge19
theorem q11EdgeS001G034082P04LogP3_exact : (q11EdgeS001G034082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P04LogP3 := by
  have hBridge1 : q11EdgeS001G034082P04LogP3 = N3.frac (435331375281431169858082167703478118395034915062072368149641629569) (9812749987003397506950056725975723735498736433855184770501144035790721) := rfl
  have hBridge2 : q11EdgeS001G034082P04LogP2 = N3.frac (57439852043407328945007858811823082093835521) (45834639785280485644164528128843871567773594881) := rfl
  have hBridge3 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt4 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge8 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge10 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge9.trans hBridge8
  have hInt11 : (45834639785280485644164528128843871567773594881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9812749987003397506950056725975723735498736433855184770501144035790721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57439852043407328945007858811823082093835521 : Int) * (7578908367529411484289 : Int) * (9812749987003397506950056725975723735498736433855184770501144035790721 : Int) = (435331375281431169858082167703478118395034915062072368149641629569 : Int) * 45834639785280485644164528128843871567773594881 * 214090260837060230912641 := rfl
  have hBridge15 : (q11EdgeS001G034082P04LogP2 * (q11EdgeS001G034082P04LogY ^ 2)) = N3.frac (435331375281431169858082167703478118395034915062072368149641629569) (9812749987003397506950056725975723735498736433855184770501144035790721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9812749987003397506950056725975723735498736433855184770501144035790721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9812749987003397506950056725975723735498736433855184770501144035790721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435331375281431169858082167703478118395034915062072368149641629569 : Int) * 9812749987003397506950056725975723735498736433855184770501144035790721 = (435331375281431169858082167703478118395034915062072368149641629569 : Int) * 9812749987003397506950056725975723735498736433855184770501144035790721 := rfl
  have hBridge19 : (q11EdgeS001G034082P04LogP2 * (q11EdgeS001G034082P04LogY ^ 2)) = q11EdgeS001G034082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 2 q11EdgeS001G034082P04LogP2 q11EdgeS001G034082P04LogP3 q11EdgeS001G034082P04LogP2_exact hBridge19
theorem q11EdgeS001G034082P04LogP4_exact : (q11EdgeS001G034082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P04LogP4 := by
  have hBridge1 : q11EdgeS001G034082P04LogP4 = N3.frac (3299336602768525102517331304116144444392367698108422904159814029382443727396549001341441) (2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161) := rfl
  have hBridge2 : q11EdgeS001G034082P04LogP3 = N3.frac (435331375281431169858082167703478118395034915062072368149641629569) (9812749987003397506950056725975723735498736433855184770501144035790721) := rfl
  have hBridge3 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt4 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge8 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge10 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge9.trans hBridge8
  have hInt11 : (9812749987003397506950056725975723735498736433855184770501144035790721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (435331375281431169858082167703478118395034915062072368149641629569 : Int) * (7578908367529411484289 : Int) * (2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161 : Int) = (3299336602768525102517331304116144444392367698108422904159814029382443727396549001341441 : Int) * 9812749987003397506950056725975723735498736433855184770501144035790721 * 214090260837060230912641 := rfl
  have hBridge15 : (q11EdgeS001G034082P04LogP3 * (q11EdgeS001G034082P04LogY ^ 2)) = N3.frac (3299336602768525102517331304116144444392367698108422904159814029382443727396549001341441) (2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3299336602768525102517331304116144444392367698108422904159814029382443727396549001341441 : Int) * 2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161 = (3299336602768525102517331304116144444392367698108422904159814029382443727396549001341441 : Int) * 2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161 := rfl
  have hBridge19 : (q11EdgeS001G034082P04LogP3 * (q11EdgeS001G034082P04LogY ^ 2)) = q11EdgeS001G034082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 3 q11EdgeS001G034082P04LogP3 q11EdgeS001G034082P04LogP4 q11EdgeS001G034082P04LogP3_exact hBridge19
theorem q11EdgeS001G034082P04LogP5_exact : (q11EdgeS001G034082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P04LogP5 := by
  have hBridge1 : q11EdgeS001G034082P04LogP5 = N3.frac (25005369786018436951758846644491924925445173863688141027269892079794757746233937744951166119233339931896120449) (449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201) := rfl
  have hBridge2 : q11EdgeS001G034082P04LogP4 = N3.frac (3299336602768525102517331304116144444392367698108422904159814029382443727396549001341441) (2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161) := rfl
  have hBridge3 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt4 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge8 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge10 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge9.trans hBridge8
  have hInt11 : (2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3299336602768525102517331304116144444392367698108422904159814029382443727396549001341441 : Int) * (7578908367529411484289 : Int) * (449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201 : Int) = (25005369786018436951758846644491924925445173863688141027269892079794757746233937744951166119233339931896120449 : Int) * 2100814204246416763155368340316700233919788717699771279586133325338099290474503746093909404161 * 214090260837060230912641 := rfl
  have hBridge15 : (q11EdgeS001G034082P04LogP4 * (q11EdgeS001G034082P04LogY ^ 2)) = N3.frac (25005369786018436951758846644491924925445173863688141027269892079794757746233937744951166119233339931896120449) (449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25005369786018436951758846644491924925445173863688141027269892079794757746233937744951166119233339931896120449 : Int) * 449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201 = (25005369786018436951758846644491924925445173863688141027269892079794757746233937744951166119233339931896120449 : Int) * 449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201 := rfl
  have hBridge19 : (q11EdgeS001G034082P04LogP4 * (q11EdgeS001G034082P04LogY ^ 2)) = q11EdgeS001G034082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 4 q11EdgeS001G034082P04LogP4 q11EdgeS001G034082P04LogP5 q11EdgeS001G034082P04LogP4_exact hBridge19
theorem q11EdgeS001G034082P04LogP6_exact : (q11EdgeS001G034082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P04LogP6 := by
  have hBridge1 : q11EdgeS001G034082P04LogP6 = N3.frac (189513406304422261363558433226360139972639476476330454669518567951797631917035441439482394288844298006207447889845916084065815125761) (96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841) := rfl
  have hBridge2 : q11EdgeS001G034082P04LogP5 = N3.frac (25005369786018436951758846644491924925445173863688141027269892079794757746233937744951166119233339931896120449) (449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201) := rfl
  have hBridge3 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hInt4 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge8 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge10 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge9.trans hBridge8
  have hInt11 : (449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25005369786018436951758846644491924925445173863688141027269892079794757746233937744951166119233339931896120449 : Int) * (7578908367529411484289 : Int) * (96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841 : Int) = (189513406304422261363558433226360139972639476476330454669518567951797631917035441439482394288844298006207447889845916084065815125761 : Int) * 449763860957316491803352996994513025245042273838336398961093489364298291494444554389532238152444552645061189552899201 * 214090260837060230912641 := rfl
  have hBridge15 : (q11EdgeS001G034082P04LogP5 * (q11EdgeS001G034082P04LogY ^ 2)) = N3.frac (189513406304422261363558433226360139972639476476330454669518567951797631917035441439482394288844298006207447889845916084065815125761) (96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189513406304422261363558433226360139972639476476330454669518567951797631917035441439482394288844298006207447889845916084065815125761 : Int) * 96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841 = (189513406304422261363558433226360139972639476476330454669518567951797631917035441439482394288844298006207447889845916084065815125761 : Int) * 96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841 := rfl
  have hBridge19 : (q11EdgeS001G034082P04LogP5 * (q11EdgeS001G034082P04LogY ^ 2)) = q11EdgeS001G034082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04LogY ^ 2) 5 q11EdgeS001G034082P04LogP5 q11EdgeS001G034082P04LogP6 q11EdgeS001G034082P04LogP5_exact hBridge19
def q11EdgeS001G034082P04LogPositive : QI := ⟨((1105511240669 : Rat) / 1099511627776), ((138188905295 : Rat) / 137438953472)⟩
theorem q11EdgeS001G034082P04LogPositive_exact : logPos q11EdgeS001G034082P04LogArgument q11EdgeS001G034082P04LogK = q11EdgeS001G034082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P04LogArgument q11EdgeS001G034082P04LogK q11EdgeS001G034082P04LogDown q11EdgeS001G034082P04LogUp q11EdgeS001G034082P04LogY q11EdgeS001G034082P04LogH0 q11EdgeS001G034082P04LogP6 q11EdgeS001G034082P04LogPositive
    q11EdgeS001G034082P04LogDown_exact q11EdgeS001G034082P04LogUp_exact q11EdgeS001G034082P04LogY_exact q11EdgeS001G034082P04LogH0_exact q11EdgeS001G034082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P04LogDown = N3.frac (187820980927) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G034082P04LogUp = N3.frac (751283923709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P04LogY = N3.frac (-87056926017) (462698887871) := rfl
  have hBridge7 : q11EdgeS001G034082P04LogH0 = N3.frac (175246923214815199955279757655538176801336463325094639466119506394929435189755723261819938049027125999454895775917295372) (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385) := rfl
  have hBridge8 : q11EdgeS001G034082P04LogP6 = N3.frac (189513406304422261363558433226360139972639476476330454669518567951797631917035441439482394288844298006207447889845916084065815125761) (96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (187820980927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187820980926 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (462698887871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462698887870 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-87056926017 : Int) * 1 < (0 : Int) * 462698887871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87056926016 rfl
  have hBridge16 : q11EdgeS001G034082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082P04LogY) = N3.frac (87056926017) (462698887871) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-87056926017) (462698887871))
  have hInt18 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-87056926017 : Int) * (175246923214815199955279757655538176801336463325094639466119506394929435189755723261819938049027125999454895775917295372 : Int) * (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 : Int) = (-15256458429019046660833851570755876428113014194417197847525254246303930223250160356306584267509677826960682043892477793510940493324 : Int) * 462698887871 * 173159086468566849344290903842887514719341275427759513600020993405254842225361153439969911688691152768348557977866192385 := rfl
  have hBridge22 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0) = N3.frac (-15256458429019046660833851570755876428113014194417197847525254246303930223250160356306584267509677826960682043892477793510940493324) (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15256458429019046660833851570755876428113014194417197847525254246303930223250160356306584267509677826960682043892477793510940493324 : Int) * (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 : Int) = (-30512916858038093321667703141511752856226028388834395695050508492607860446500320712613168535019355653921364087784955587021880986648 : Int) * 1 * 80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) = N3.frac (-30512916858038093321667703141511752856226028388834395695050508492607860446500320712613168535019355653921364087784955587021880986648) (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44553304742679552927982809803799790609789669169811577835962453994559056601673493776767664748427497574757383623560201392035778836657120647420785925528511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87056926017 : Int) * (189513406304422261363558433226360139972639476476330454669518567951797631917035441439482394288844298006207447889845916084065815125761 : Int) * (44553304742679552927982809803799790609789669169811577835962453994559056601673493776767664748427497574757383623560201392035778836657120647420785925528511 : Int) = (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937 : Int) * 462698887871 * 96290062307435177941560014637988566979417928296720891592545709792147702686634828098708457611769511334281941446296650357646951450623709699841 := rfl
  have hBridge32 : ((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) = N3.frac (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937) (44553304742679552927982809803799790609789669169811577835962453994559056601673493776767664748427497574757383623560201392035778836657120647420785925528511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (462698887871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-87056926017 : Int) * (-87056926017 : Int) * (214090260837060230912641 : Int) = (7578908367529411484289 : Int) * 462698887871 * 462698887871 := rfl
  have hBridge37 : (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) = N3.frac (7578908367529411484289) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082P04LogY ^ 2) = (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogY) := pow_two q11EdgeS001G034082P04LogY
  have hBridge39 : (q11EdgeS001G034082P04LogY ^ 2) = N3.frac (7578908367529411484289) (214090260837060230912641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214090260837060230912641 - (7578908367529411484289 : Int) * 1) * (214090260837060230912641 : Int) = (206511352469530819428352 : Int) * 1 * 214090260837060230912641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2)) = N3.frac (206511352469530819428352) (214090260837060230912641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (44553304742679552927982809803799790609789669169811577835962453994559056601673493776767664748427497574757383623560201392035778836657120647420785925528511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214090260837060230912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (42976094211032005463372485940860401129995843102303904626694315749976076377238829728775760538653991400833322294258316215448365668702842238288934828244992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (206511352469530819428352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937 : Int) * 214090260837060230912641 * (42976094211032005463372485940860401129995843102303904626694315749976076377238829728775760538653991400833322294258316215448365668702842238288934828244992 : Int) = (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937 : Int) * 44553304742679552927982809803799790609789669169811577835962453994559056601673493776767664748427497574757383623560201392035778836657120647420785925528511 * (206511352469530819428352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))) = N3.frac (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937) (42976094211032005463372485940860401129995843102303904626694315749976076377238829728775760538653991400833322294258316215448365668702842238288934828244992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (42976094211032005463372485940860401129995843102303904626694315749976076377238829728775760538653991400833322294258316215448365668702842238288934828244992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937 : Int) * (21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496 : Int) = (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937 : Int) * 1 * 42976094211032005463372485940860401129995843102303904626694315749976076377238829728775760538653991400833322294258316215448365668702842238288934828244992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2)))) = N3.frac (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937) (21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G034082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G034082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G034082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751283923709 : Int) * 274877906944 - (187820980927 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G034082P04LogUp - q11EdgeS001G034082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751283923708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (187820980927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (751283923708 : Int) = (1 : Int) * 1099511627776 * (187820980927 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082P04LogUp - q11EdgeS001G034082P04LogDown) / q11EdgeS001G034082P04LogDown) = N3.frac (1) (751283923708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30512916858038093321667703141511752856226028388834395695050508492607860446500320712613168535019355653921364087784955587021880986648 : Int) * 21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496 - (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937 : Int) * 80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335) * (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) = (-3150631870423801805303178783662050392896307154596803872050530311654707224897664197575459834888090847506552035685754192284381261852963224830117481764537793 : Int) * 80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 * 21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) = N3.frac (-3150631870423801805303178783662050392896307154596803872050530311654707224897664197575459834888090847506552035685754192284381261852963224830117481764537793) (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3150631870423801805303178783662050392896307154596803872050530311654707224897664197575459834888090847506552035685754192284381261852963224830117481764537793 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960) * (788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 : Int) = (793270126830152092540104116541327662497006860945884792448737415839369746099181459801597240587340500600506616884265718241818570288577570311859369104516857740788142362639 : Int) * 8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) + ((q11EdgeS001G034082P04LogK : Rat) * L2.lo)) = N3.frac (793270126830152092540104116541327662497006860945884792448737415839369746099181459801597240587340500600506616884265718241818570288577570311859369104516857740788142362639) (788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30512916858038093321667703141511752856226028388834395695050508492607860446500320712613168535019355653921364087784955587021880986648 : Int) * 21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496 + (16498454591873750187455144061243669319795839307813512243808250155187433663957152307363954782377941379958702397700698682060108019962174927823937 : Int) * 80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335) * (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) = (-3150631857719991769560391139321589465738681778354007605034125883922354605403340276328452558217845665075537173117553346054843276666680049459242787340106303 : Int) * 80120516733764205990821806791205453173990350834131026743969613170864040705012176447999864098059479953511840665645251850188829062335 * 21488047105516002731686242970430200564997921551151952313347157874988038188619414864387880269326995700416661147129158107724182834351421119144467414122496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) = N3.frac (-3150631857719991769560391139321589465738681778354007605034125883922354605403340276328452558217845665075537173117553346054843276666680049459242787340106303) (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751283923708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3150631857719991769560391139321589465738681778354007605034125883922354605403340276328452558217845665075537173117553346054843276666680049459242787340106303 : Int) * 751283923708 + (1 : Int) * 8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960) * (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) = (-3150631857708980089588866723202997883776062318456434870485256793348138578082168055051958475621815557526301653006734115462596581388784225067330365887429183 : Int) * 8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 * 751283923708 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) + ((q11EdgeS001G034082P04LogUp - q11EdgeS001G034082P04LogDown) / q11EdgeS001G034082P04LogDown)) = N3.frac (-3150631857708980089588866723202997883776062318456434870485256793348138578082168055051958475621815557526301653006734115462596581388784225067330365887429183) (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3150631857708980089588866723202997883776062318456434870485256793348138578082168055051958475621815557526301653006734115462596581388784225067330365887429183 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960) * (788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 : Int) = (793270128042731983337800979403943231728387632890655629851111866322783027549145358850139468205702187252292376856494899866336536515867576139356349453061856316164771229681 : Int) * 8272898135623661051699203543615627217524199797193501640638655781870394702618474722789333903690893344660414541644725871473810391225297130870619954437160960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) + ((q11EdgeS001G034082P04LogUp - q11EdgeS001G034082P04LogDown) / q11EdgeS001G034082P04LogDown)) + ((q11EdgeS001G034082P04LogK : Rat) * L2.hi)) = N3.frac (793270128042731983337800979403943231728387632890655629851111866322783027549145358850139468205702187252292376856494899866336536515867576139356349453061856316164771229681) (788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105511240669 : Int) * 788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 ≤ (793270126830152092540104116541327662497006860945884792448737415839369746099181459801597240587340500600506616884265718241818570288577570311859369104516857740788142362639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501847424036307647023943634921618460486375652595649737268922233290600389884815175179341086933181695320190177787264569585754661738287119434869241182596278304429377060864 rfl
  have hInt115 : (793270126830152092540104116541327662497006860945884792448737415839369746099181459801597240587340500600506616884265718241818570288577570311859369104516857740788142362639 : Int) * 1099511627776 < ((1105511240669 : Int)+1) * 788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287117623382635858425275453023902628831346648619856019170158556453814388120639338636475210949937253107049673367513517217091330466884192026638551713403721695570622939135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) + ((q11EdgeS001G034082P04LogK : Rat) * L2.lo))) = N3.frac (1105511240669) 1099511627776 := root129_rdn_cert (1105511240669 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105511242360 : Int)-1) * 788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 < (793270128042731983337800979403943231728387632890655629851111866322783027549145358850139468205702187252292376856494899866336536515867576139356349453061856316164771229681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396606825441784235726772589507271254598103201970276893713634740817057699965089154987759461279971097567773769514394950700655735606501472240094463738554516173209475219455 rfl
  have hInt119 : (793270128042731983337800979403943231728387632890655629851111866322783027549145358850139468205702187252292376856494899866336536515867576139356349453061856316164771229681 : Int) * 1099511627776 ≤ (1105511242360 : Int) * 788965047418943505449219087945521089317722301215505756439080789744414778005454513815816297883118948427239851154778086802845992205171311461507792896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392358221977159269722446498438249834719619099245228862725446048927357078040365358828056836603147850859466081640383136102190256598669839221413329157445483826790524780544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) + ((q11EdgeS001G034082P04LogUp - q11EdgeS001G034082P04LogDown) / q11EdgeS001G034082P04LogDown)) + ((q11EdgeS001G034082P04LogK : Rat) * L2.hi))) = N3.frac (1105511242360) 1099511627776 := root129_rup_cert (1105511242360 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082P04LogPositive.lo = N3.frac (1105511240669) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G034082P04LogPositive.hi = N3.frac (138188905295) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105511240669 : Int) * 1099511627776 = (1105511240669 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) + ((q11EdgeS001G034082P04LogK : Rat) * L2.lo))) = q11EdgeS001G034082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105511242360 : Int) * 137438953472 = (138188905295 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082P04LogY * q11EdgeS001G034082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P04LogY) * q11EdgeS001G034082P04LogP6) / ((1 : Rat) - (q11EdgeS001G034082P04LogY ^ 2))))) + ((q11EdgeS001G034082P04LogUp - q11EdgeS001G034082P04LogDown) / q11EdgeS001G034082P04LogDown)) + ((q11EdgeS001G034082P04LogK : Rat) * L2.hi))) = q11EdgeS001G034082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082P04LogValue : QI := ⟨((1105511240669 : Rat) / 1099511627776), ((138188905295 : Rat) / 137438953472)⟩
theorem q11EdgeS001G034082P04LogValue_exact : logI q11EdgeS001G034082P04LogArgument = q11EdgeS001G034082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P04LogArgument q11EdgeS001G034082P04LogK q11EdgeS001G034082P04LogPositive q11EdgeS001G034082P04LogValue q11EdgeS001G034082P04LogK_exact q11EdgeS001G034082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P04LogArgument = N3.frac (110042842368265059312255585659500444748041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (110042842368265059312255585659500444748041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110042842368265059312255585659500444748040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P04LogPositive.lo = N3.frac (1105511240669) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G034082P04LogPositive.hi = N3.frac (138188905295) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G034082P04LogValue.lo = N3.frac (1105511240669) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G034082P04LogValue.hi = N3.frac (138188905295) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1105511240669 : Int) * 1099511627776 = (1105511240669 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G034082P04LogPositive.lo = q11EdgeS001G034082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138188905295 : Int) * 137438953472 = (138188905295 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G034082P04LogPositive.hi = q11EdgeS001G034082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P04AtanMagnitude : Rat := ((330690875002180002179 : Rat) / 26198999190000000000)
def q11EdgeS001G034082P04AtanReduced : Rat := ((26198999190000000000 : Rat) / 330690875002180002179)
def q11EdgeS001G034082P04AtanRatio : Rat := ((26198999190000000000 : Rat) / 330690875002180002179)
def q11EdgeS001G034082P04AtanDown : Rat := ((87108857313 : Rat) / 1099511627776)
def q11EdgeS001G034082P04AtanUp : Rat := ((43554428657 : Rat) / 549755813888)
def q11EdgeS001G034082P04AtanIndex : Nat := 0
theorem q11EdgeS001G034082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P04AtanArgument = q11EdgeS001G034082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P04AtanArgument = N3.frac (330690875002180002179) (26198999190000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (0 : Int) * 26198999190000000000 ≤ (330690875002180002179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330690875002180002179 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P04AtanMagnitude = N3.frac (330690875002180002179) (26198999190000000000) := rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330690875002180002179 : Int) * 26198999190000000000 = (330690875002180002179 : Int) * 26198999190000000000 := rfl
  have hBridge11 : q11EdgeS001G034082P04AtanArgument = q11EdgeS001G034082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P04AtanMagnitude = q11EdgeS001G034082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P04AtanMagnitude = N3.frac (330690875002180002179) (26198999190000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (1 : Int) * 26198999190000000000 < (330690875002180002179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304491875812180002178 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26198999190000000000 * (330690875002180002179 : Int) = (26198999190000000000 : Int) * 1 * (330690875002180002179 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P04AtanMagnitude) = N3.frac (26198999190000000000) (330690875002180002179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P04AtanReduced = N3.frac (26198999190000000000) (330690875002180002179) := rfl
  have hInt14 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26198999190000000000 : Int) * 330690875002180002179 = (26198999190000000000 : Int) * 330690875002180002179 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P04AtanMagnitude) = q11EdgeS001G034082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P04AtanIndex_exact : atIdx q11EdgeS001G034082P04AtanReduced = q11EdgeS001G034082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P04AtanReduced = N3.frac (26198999190000000000) (330690875002180002179) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (330690875002180002179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330690875002180002178 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26198999190000000000 : Int) * 8 < (1 : Int) * 330690875002180002179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121098881482180002178 rfl
  have hBridge13 : q11EdgeS001G034082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P04AtanIndex]
theorem q11EdgeS001G034082P04AtanRatio_exact : (q11EdgeS001G034082P04AtanReduced - (q11EdgeS001G034082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P04AtanReduced * ((q11EdgeS001G034082P04AtanIndex : Rat) / 4)) = q11EdgeS001G034082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P04AtanReduced = N3.frac (26198999190000000000) (330690875002180002179) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26198999190000000000 : Int) * 1 - (0 : Int) * 330690875002180002179) * (330690875002180002179 : Int) = (26198999190000000000 : Int) * 330690875002180002179 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P04AtanReduced - ((q11EdgeS001G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (26198999190000000000) (330690875002180002179) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26198999190000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330690875002180002179 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P04AtanReduced * ((q11EdgeS001G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P04AtanReduced * ((q11EdgeS001G034082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26198999190000000000 : Int) * 1 * (330690875002180002179 : Int) = (26198999190000000000 : Int) * 330690875002180002179 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P04AtanReduced - ((q11EdgeS001G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P04AtanReduced * ((q11EdgeS001G034082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26198999190000000000) (330690875002180002179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P04AtanRatio = N3.frac (26198999190000000000) (330690875002180002179) := rfl
  have hInt35 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (330690875002180002179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26198999190000000000 : Int) * 330690875002180002179 = (26198999190000000000 : Int) * 330690875002180002179 := rfl
  have hBridge38 : ((q11EdgeS001G034082P04AtanReduced - ((q11EdgeS001G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P04AtanReduced * ((q11EdgeS001G034082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P04AtanDown_exact : rdn q11EdgeS001G034082P04AtanRatio = q11EdgeS001G034082P04AtanDown := by
  have hBridge1 : q11EdgeS001G034082P04AtanRatio = N3.frac (26198999190000000000) (330690875002180002179) := rfl
  have hInt2 : 0 < (330690875002180002179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87108857313 : Int) * 330690875002180002179 ≤ (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222989127687459914973 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 < ((87108857313 : Int)+1) * 330690875002180002179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107701747314720087205 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P04AtanRatio) = N3.frac (87108857313) 1099511627776 := root129_rdn_cert (87108857313 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87108857313 : Int) * 1099511627776 = (87108857313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P04AtanRatio) = q11EdgeS001G034082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P04AtanUp_exact : rup q11EdgeS001G034082P04AtanRatio = q11EdgeS001G034082P04AtanUp := by
  have hBridge1 : q11EdgeS001G034082P04AtanRatio = N3.frac (26198999190000000000) (330690875002180002179) := rfl
  have hInt2 : 0 < (330690875002180002179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87108857314 : Int)-1) * 330690875002180002179 < (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222989127687459914972 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 ≤ (87108857314 : Int) * 330690875002180002179 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107701747314720087206 rfl
  have hBridge5 : (rup q11EdgeS001G034082P04AtanRatio) = N3.frac (87108857314) 1099511627776 := root129_rup_cert (87108857314 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P04AtanUp = N3.frac (43554428657) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87108857314 : Int) * 549755813888 = (43554428657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P04AtanRatio) = q11EdgeS001G034082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P04AtanH0 : Rat := ((992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G034082P04AtanH1 : Rat := ((819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G034082P04AtanH2 : Rat := ((135440246984959344323406955419640949921460092514993284770786106496960342557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G034082P04AtanH3 : Rat := ((15998438608839465958382327077495426714978207313031 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G034082P04AtanH4 : Rat := ((13229892438559531579548215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P04AtanP1 : Rat := ((7587953022376593579969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082P04AtanP2 : Rat := ((57577031069794081270524967157109867598040961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082P04AtanP3 : Rat := ((436891806925515032148953619031556897968266944809935982594091110209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082P04AtanP4 : Rat := ((3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082P04AtanP5 : Rat := ((25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082P04AtanP6 : Rat := ((190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082P04AtanH6_exact : hsum (-q11EdgeS001G034082P04AtanDown ^ 2) 6 0 = q11EdgeS001G034082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge8 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (-7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P04AtanH5_exact : hsum (-q11EdgeS001G034082P04AtanDown ^ 2) 5 1 = q11EdgeS001G034082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge8 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (-7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7587953022376593579969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH6)) = q11EdgeS001G034082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P04AtanDown ^ 2) 5 0 q11EdgeS001G034082P04AtanH6 q11EdgeS001G034082P04AtanH5 q11EdgeS001G034082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bffd96e07eb18c8a : q11EdgeS001G034082P04AtanH4 = N3.frac (13229892438559531579548215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanH4_exact : hsum (-q11EdgeS001G034082P04AtanDown ^ 2) 4 2 = q11EdgeS001G034082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge8 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (-7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P04AtanH4 = N3.frac (13229892438559531579548215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bffd96e07eb18c8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7587953022376593579969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7587953022376593579969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH5) = N3.frac (-7587953022376593579969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7587953022376593579969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229892438559531579548215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH5)) = N3.frac (13229892438559531579548215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229892438559531579548215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229892438559531579548215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH5)) = q11EdgeS001G034082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P04AtanDown ^ 2) 4 1 q11EdgeS001G034082P04AtanH5 q11EdgeS001G034082P04AtanH4 q11EdgeS001G034082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_686410630af2cd52 : q11EdgeS001G034082P04AtanH3 = N3.frac (15998438608839465958382327077495426714978207313031) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanH3_exact : hsum (-q11EdgeS001G034082P04AtanDown ^ 2) 3 3 = q11EdgeS001G034082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge8 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (-7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P04AtanH3 = N3.frac (15998438608839465958382327077495426714978207313031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_686410630af2cd52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P04AtanH4 = N3.frac (13229892438559531579548215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bffd96e07eb18c8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7587953022376593579969 : Int) * (13229892438559531579548215 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11154200257209448836886583197669500176721522815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH4) = N3.frac (-11154200257209448836886583197669500176721522815) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11154200257209448836886583197669500176721522815 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15998438608839465958382327077495426714978207313031 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH4)) = N3.frac (15998438608839465958382327077495426714978207313031) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15998438608839465958382327077495426714978207313031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15998438608839465958382327077495426714978207313031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH4)) = q11EdgeS001G034082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P04AtanDown ^ 2) 3 2 q11EdgeS001G034082P04AtanH4 q11EdgeS001G034082P04AtanH3 q11EdgeS001G034082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0103d169b545a52c : q11EdgeS001G034082P04AtanH2 = N3.frac (135440246984959344323406955419640949921460092514993284770786106496960342557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanH2_exact : hsum (-q11EdgeS001G034082P04AtanDown ^ 2) 2 4 = q11EdgeS001G034082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge8 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (-7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P04AtanH2 = N3.frac (135440246984959344323406955419640949921460092514993284770786106496960342557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0103d169b545a52c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P04AtanH3 = N3.frac (15998438608839465958382327077495426714978207313031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_686410630af2cd52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7587953022376593579969 : Int) * (15998438608839465958382327077495426714978207313031 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-121395400595249810901390427512755159451233508885875000915514200514276039 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH3) = N3.frac (-121395400595249810901390427512755159451233508885875000915514200514276039) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-121395400595249810901390427512755159451233508885875000915514200514276039 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135440246984959344323406955419640949921460092514993284770786106496960342557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH3)) = N3.frac (135440246984959344323406955419640949921460092514993284770786106496960342557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135440246984959344323406955419640949921460092514993284770786106496960342557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135440246984959344323406955419640949921460092514993284770786106496960342557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH3)) = q11EdgeS001G034082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P04AtanDown ^ 2) 2 3 q11EdgeS001G034082P04AtanH3 q11EdgeS001G034082P04AtanH2 q11EdgeS001G034082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a4ff4b604b268b1 : q11EdgeS001G034082P04AtanH1 = N3.frac (819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanH1_exact : hsum (-q11EdgeS001G034082P04AtanDown ^ 2) 1 5 = q11EdgeS001G034082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge8 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (-7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P04AtanH1 = N3.frac (819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a4ff4b604b268b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P04AtanH2 = N3.frac (135440246984959344323406955419640949921460092514993284770786106496960342557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0103d169b545a52c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7587953022376593579969 : Int) * (135440246984959344323406955419640949921460092514993284770786106496960342557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1027714231460954572789885750688954587575851143679057381105980276029049092551600542474161213440733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH2) = N3.frac (-1027714231460954572789885750688954587575851143679057381105980276029049092551600542474161213440733) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1027714231460954572789885750688954587575851143679057381105980276029049092551600542474161213440733 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH2)) = N3.frac (819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH2)) = q11EdgeS001G034082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P04AtanDown ^ 2) 1 4 q11EdgeS001G034082P04AtanH2 q11EdgeS001G034082P04AtanH1 q11EdgeS001G034082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c421c7db46459f53 : q11EdgeS001G034082P04AtanH0 = N3.frac (992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanH0_exact : hsum (-q11EdgeS001G034082P04AtanDown ^ 2) 0 6 = q11EdgeS001G034082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge8 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (-7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P04AtanH0 = N3.frac (992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c421c7db46459f53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P04AtanH1 = N3.frac (819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a4ff4b604b268b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7587953022376593579969 : Int) * (819271866135167518003713699623210700359313687676274144286293078183467447147891810131417919830259561 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2072198810929485451249414948644428232504075075434483415703837610840057080931309252975646899096486020575099942297160111203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH1) = N3.frac (-2072198810929485451249414948644428232504075075434483415703837610840057080931309252975646899096486020575099942297160111203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2072198810929485451249414948644428232504075075434483415703837610840057080931309252975646899096486020575099942297160111203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH1)) = N3.frac (992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P04AtanDown ^ 2)) * q11EdgeS001G034082P04AtanH1)) = q11EdgeS001G034082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P04AtanDown ^ 2) 0 5 q11EdgeS001G034082P04AtanH1 q11EdgeS001G034082P04AtanH0 q11EdgeS001G034082P04AtanH1_exact hBridge33
theorem q11EdgeS001G034082P04AtanP0_exact : (q11EdgeS001G034082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2bc716c19eea7a85 : q11EdgeS001G034082P04AtanP1 = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanP1_exact : (q11EdgeS001G034082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P04AtanP1 = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2bc716c19eea7a85
  have hBridge2 : q11EdgeS001G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge10 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7587953022376593579969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P04AtanP0 * (q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7587953022376593579969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7587953022376593579969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P04AtanP0 * (q11EdgeS001G034082P04AtanDown ^ 2)) = q11EdgeS001G034082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04AtanDown ^ 2) 0 q11EdgeS001G034082P04AtanP0 q11EdgeS001G034082P04AtanP1 q11EdgeS001G034082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ce7eeeb1bddfbe8 : q11EdgeS001G034082P04AtanP2 = N3.frac (57577031069794081270524967157109867598040961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanP2_exact : (q11EdgeS001G034082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P04AtanP2 = N3.frac (57577031069794081270524967157109867598040961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ce7eeeb1bddfbe8
  have hBridge2 : q11EdgeS001G034082P04AtanP1 = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2bc716c19eea7a85
  have hBridge3 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge10 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7587953022376593579969 : Int) * (7587953022376593579969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (57577031069794081270524967157109867598040961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P04AtanP1 * (q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (57577031069794081270524967157109867598040961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57577031069794081270524967157109867598040961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (57577031069794081270524967157109867598040961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P04AtanP1 * (q11EdgeS001G034082P04AtanDown ^ 2)) = q11EdgeS001G034082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04AtanDown ^ 2) 1 q11EdgeS001G034082P04AtanP1 q11EdgeS001G034082P04AtanP2 q11EdgeS001G034082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7021c52a64d42bf4 : q11EdgeS001G034082P04AtanP3 = N3.frac (436891806925515032148953619031556897968266944809935982594091110209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanP3_exact : (q11EdgeS001G034082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P04AtanP3 = N3.frac (436891806925515032148953619031556897968266944809935982594091110209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7021c52a64d42bf4
  have hBridge2 : q11EdgeS001G034082P04AtanP2 = N3.frac (57577031069794081270524967157109867598040961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ce7eeeb1bddfbe8
  have hBridge3 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge10 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57577031069794081270524967157109867598040961 : Int) * (7587953022376593579969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (436891806925515032148953619031556897968266944809935982594091110209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P04AtanP2 * (q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (436891806925515032148953619031556897968266944809935982594091110209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (436891806925515032148953619031556897968266944809935982594091110209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (436891806925515032148953619031556897968266944809935982594091110209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P04AtanP2 * (q11EdgeS001G034082P04AtanDown ^ 2)) = q11EdgeS001G034082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04AtanDown ^ 2) 2 q11EdgeS001G034082P04AtanP2 q11EdgeS001G034082P04AtanP3 q11EdgeS001G034082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57c22be8705ca8f0 : q11EdgeS001G034082P04AtanP4 = N3.frac (3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanP4_exact : (q11EdgeS001G034082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P04AtanP4 = N3.frac (3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57c22be8705ca8f0
  have hBridge2 : q11EdgeS001G034082P04AtanP3 = N3.frac (436891806925515032148953619031556897968266944809935982594091110209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7021c52a64d42bf4
  have hBridge3 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge10 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (436891806925515032148953619031556897968266944809935982594091110209 : Int) * (7587953022376593579969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P04AtanP3 * (q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P04AtanP3 * (q11EdgeS001G034082P04AtanDown ^ 2)) = q11EdgeS001G034082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04AtanDown ^ 2) 3 q11EdgeS001G034082P04AtanP3 q11EdgeS001G034082P04AtanP4 q11EdgeS001G034082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ab001b7bbf963d9 : q11EdgeS001G034082P04AtanP5 = N3.frac (25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanP5_exact : (q11EdgeS001G034082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P04AtanP5 = N3.frac (25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ab001b7bbf963d9
  have hBridge2 : q11EdgeS001G034082P04AtanP4 = N3.frac (3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57c22be8705ca8f0
  have hBridge3 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge10 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3315114506812032966730284620954437447951689406962847066055992975020535044177365033803521 : Int) * (7587953022376593579969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P04AtanP4 * (q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P04AtanP4 * (q11EdgeS001G034082P04AtanDown ^ 2)) = q11EdgeS001G034082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04AtanDown ^ 2) 4 q11EdgeS001G034082P04AtanP4 q11EdgeS001G034082P04AtanP5 q11EdgeS001G034082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3235085c360d7423 : q11EdgeS001G034082P04AtanP6 = N3.frac (190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanP6_exact : (q11EdgeS001G034082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P04AtanP6 = N3.frac (190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3235085c360d7423
  have hBridge2 : q11EdgeS001G034082P04AtanP5 = N3.frac (25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ab001b7bbf963d9
  have hBridge3 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87108857313 : Int) * (87108857313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7587953022376593579969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P04AtanDown ^ 2) = (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanDown) := pow_two q11EdgeS001G034082P04AtanDown
  have hBridge10 : (q11EdgeS001G034082P04AtanDown ^ 2) = N3.frac (7587953022376593579969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25154933141488855975992197980799153915350525137729726056533118648000514016392638595823134792867852673947270849 : Int) * (7587953022376593579969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P04AtanP5 * (q11EdgeS001G034082P04AtanDown ^ 2)) = N3.frac (190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P04AtanP5 * (q11EdgeS001G034082P04AtanDown ^ 2)) = q11EdgeS001G034082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P04AtanDown ^ 2) 5 q11EdgeS001G034082P04AtanP5 q11EdgeS001G034082P04AtanP6 q11EdgeS001G034082P04AtanP5_exact hBridge19
def q11EdgeS001G034082P04AtanSeries : QI := ⟨((1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Rat) / (5005 * 2 ^ 520)), ((1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G034082P04AtanShifted : QI := ⟨((1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Rat) / (5005 * 2 ^ 520)), ((1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G034082P04AtanPositive : QI := ⟨((488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923 : Rat) / (95462799072265625 * 2 ^ 520)), ((488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G034082P04AtanValue : QI := ⟨((1640181534955 : Rat) / 1099511627776), ((1640181534957 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9f4bf9e8398e5320 : q11EdgeS001G034082P04AtanSeries.lo = N3.frac (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe26147d260bd615 : q11EdgeS001G034082P04AtanSeries.hi = N3.frac (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanSeries_exact : atser q11EdgeS001G034082P04AtanRatio = q11EdgeS001G034082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P04AtanRatio q11EdgeS001G034082P04AtanDown q11EdgeS001G034082P04AtanUp q11EdgeS001G034082P04AtanH0 q11EdgeS001G034082P04AtanP6 q11EdgeS001G034082P04AtanSeries
    q11EdgeS001G034082P04AtanDown_exact q11EdgeS001G034082P04AtanUp_exact q11EdgeS001G034082P04AtanH0_exact q11EdgeS001G034082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P04AtanDown = N3.frac (87108857313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P04AtanUp = N3.frac (43554428657) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082P04AtanH0 = N3.frac (992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c421c7db46459f53
  have hBridge7 : q11EdgeS001G034082P04AtanP6 = N3.frac (190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3235085c360d7423
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87108857313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87108857313 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (87108857313 : Int) * (992094004252530321566279466272515143384432655163816569024100014657309277395552550679437814113756579082247621267210624838557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (86420175057516479000523044699814317598706280064122630151625543835024762437160323397928349752691839397690508532299114564579435373817341 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanH0) = N3.frac (86420175057516479000523044699814317598706280064122630151625543835024762437160323397928349752691839397690508532299114564579435373817341) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87108857313 : Int) * (190874450958641504607986889991544379281429315904671338495024384816959522620702626308915458748994002325927120434137527705362184023681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16626855313253518889216762000448067111333179749835217135123803297476130678463380894947676555946056030901975654334252515104978793104876442029153 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanP6) = N3.frac (16626855313253518889216762000448067111333179749835217135123803297476130678463380894947676555946056030901975654334252515104978793104876442029153) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16626855313253518889216762000448067111333179749835217135123803297476130678463380894947676555946056030901975654334252515104978793104876442029153 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16626855313253518889216762000448067111333179749835217135123803297476130678463380894947676555946056030901975654334252515104978793104876442029153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanP6) / (13 : Rat)) = N3.frac (16626855313253518889216762000448067111333179749835217135123803297476130678463380894947676555946056030901975654334252515104978793104876442029153) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((86420175057516479000523044699814317598706280064122630151625543835024762437160323397928349752691839397690508532299114564579435373817341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16626855313253518889216762000448067111333179749835217135123803297476130678463380894947676555946056030901975654334252515104978793104876442029153 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanH0) - ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanP6) / (13 : Rat))) = N3.frac (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((86420175057516479000523044699814317598706280064122630151625543835024762437160323397928349752691839397690508532299114564579435373817341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16626855313253518889216762000448067111333179749835217135123803297476130678463380894947676555946056030901975654334252515104978793104876442029153 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1358182552514428351957782628523684138999926587785388103593656496525325824303880734930228119554887281957539098725243565513650054153092355162968323820643372998113 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanH0) + ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanP6) / (13 : Rat))) = N3.frac (1358182552514428351957782628523684138999926587785388103593656496525325824303880734930228119554887281957539098725243565513650054153092355162968323820643372998113) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43554428657 : Int) * 1099511627776 - (87108857313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082P04AtanUp - q11EdgeS001G034082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1358182552514428351957782628523684138999926587785388103593656496525325824303880734930228119554887281957539098725243565513650054153092355162968323820643372998113 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanH0) + ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P04AtanUp - q11EdgeS001G034082P04AtanDown)) = N3.frac (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P04AtanSeries.lo = N3.frac (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f4bf9e8398e5320
  have hBridge52 : q11EdgeS001G034082P04AtanSeries.hi = N3.frac (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe26147d260bd615
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanH0) - ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanP6) / (13 : Rat))) = q11EdgeS001G034082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanH0) + ((q11EdgeS001G034082P04AtanDown * q11EdgeS001G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P04AtanUp - q11EdgeS001G034082P04AtanDown)) = q11EdgeS001G034082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0eb187accb0ec25a : q11EdgeS001G034082P04AtanShifted.lo = N3.frac (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f08d739e7b19a14f : q11EdgeS001G034082P04AtanShifted.hi = N3.frac (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanShifted_exact : atanS q11EdgeS001G034082P04AtanReduced = q11EdgeS001G034082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P04AtanReduced q11EdgeS001G034082P04AtanRatio q11EdgeS001G034082P04AtanIndex q11EdgeS001G034082P04AtanSeries q11EdgeS001G034082P04AtanShifted
    q11EdgeS001G034082P04AtanIndex_exact q11EdgeS001G034082P04AtanRatio_exact q11EdgeS001G034082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P04AtanSeries.lo = N3.frac (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f4bf9e8398e5320
  have hBridge5 : q11EdgeS001G034082P04AtanSeries.hi = N3.frac (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe26147d260bd615
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P04AtanSeries.lo) = N3.frac (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P04AtanSeries.hi) = N3.frac (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P04AtanShifted.lo = N3.frac (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eb187accb0ec25a
  have hBridge17 : q11EdgeS001G034082P04AtanShifted.hi = N3.frac (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f08d739e7b19a14f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P04AtanSeries.lo) = q11EdgeS001G034082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P04AtanSeries.hi) = q11EdgeS001G034082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f527836fc61701a1 : q11EdgeS001G034082P04AtanPositive.lo = N3.frac (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d246040e5cd37c7 : q11EdgeS001G034082P04AtanPositive.hi = N3.frac (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P04AtanPositive_exact : atanP q11EdgeS001G034082P04AtanMagnitude = q11EdgeS001G034082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P04AtanMagnitude q11EdgeS001G034082P04AtanReduced q11EdgeS001G034082P04AtanShifted q11EdgeS001G034082P04AtanPositive
    q11EdgeS001G034082P04AtanReduced_exact q11EdgeS001G034082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P04AtanMagnitude = N3.frac (330690875002180002179) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (1 : Int) * 26198999190000000000 < (330690875002180002179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304491875812180002178 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P04AtanShifted.lo = N3.frac (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eb187accb0ec25a
  have hBridge24 : q11EdgeS001G034082P04AtanShifted.hi = N3.frac (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f08d739e7b19a14f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1358182552530052703452114169641749033135041385145659837297694677135375904886805720483021046483589414003371876040898499303912694300684072281243161688601355328993 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P04AtanShifted.hi) = N3.frac (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1358182552514415549279191423314139442093186242773712377045249123408131778975341678309605702751598172246591020262099770992396216778655724329297633065783010550303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P04AtanShifted.lo) = N3.frac (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P04AtanPositive.lo = N3.frac (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f527836fc61701a1
  have hBridge46 : q11EdgeS001G034082P04AtanPositive.hi = N3.frac (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d246040e5cd37c7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P04AtanShifted.hi) = q11EdgeS001G034082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P04AtanShifted.lo) = q11EdgeS001G034082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P04AtanValue_exact : atanI q11EdgeS001G034082P04AtanArgument = q11EdgeS001G034082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P04AtanArgument q11EdgeS001G034082P04AtanMagnitude q11EdgeS001G034082P04AtanPositive q11EdgeS001G034082P04AtanValue
    q11EdgeS001G034082P04AtanMagnitude_exact q11EdgeS001G034082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P04AtanArgument = N3.frac (330690875002180002179) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (0 : Int) * 26198999190000000000 ≤ (330690875002180002179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330690875002180002179 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P04AtanPositive.lo = N3.frac (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f527836fc61701a1
  have hBridge10 : q11EdgeS001G034082P04AtanPositive.hi = N3.frac (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d246040e5cd37c7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1640181534955 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21134918616970582348470780582144515846946641123166909487867665137549290067694090547070446384802404226367710991751740309467448539858960406894784422320961528901416527748661248 rfl
  have hInt13 : (488791900952342279131919708236164811930162635287611007029126782556135980620241219661521967747585012793423524455191636762635529517264649637444398652956367574778771786012749923 : Int) * 1099511627776 < ((1640181534955 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 306531481233433218839849508070298159289939227685743875939409800808873702952413832396744889857020601904436046089417022798555198840384167437743401189375576071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P04AtanPositive.lo) = N3.frac (1640181534955) 1099511627776 := root129_rdn_cert (1640181534955 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1640181534957 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21403412048464697559637414333127414543671510239049829130652350519455218041989284286447819745888141393754959872945348501874507208133114714883890299296342207319828135344603135 rfl
  have hInt17 : (488791900952640534179886065029568320023053683263541285671467049030293070518284132453851268681694784771972802395609406736975394202672560026164625274539634773043748907918888861 : Int) * 1099511627776 ≤ (1640181534957 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 306262987801939103628682874319315260593214358569860956296625115426967774978118638657367516495934864737048797208223414606148140172110013129754295312400195392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G034082P04AtanPositive.hi) = N3.frac (1640181534957) 1099511627776 := root129_rup_cert (1640181534957 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P04AtanValue.lo = N3.frac (1640181534955) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G034082P04AtanValue.hi = N3.frac (1640181534957) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640181534955 : Int) * 1099511627776 = (1640181534955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P04AtanPositive.lo) = q11EdgeS001G034082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640181534957 : Int) * 1099511627776 = (1640181534957 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P04AtanPositive.hi) = q11EdgeS001G034082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P04 : EV := ⟨⟨((-343466382429 : Rat) / 549755813888), ((-686932763463 : Rat) / 1099511627776)⟩, ⟨((1105511240669 : Rat) / 2199023255552), ((138188905295 : Rat) / 274877906944)⟩, ⟨((1640181534955 : Rat) / 1099511627776), ((1640181534957 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G034082P04AtU_exact : edge q11EdgeS001G034082P04U q11EdgeS001G034082Y = q11EdgeS001G034082P04 := by
  refine q11Edge082_exact q11EdgeS001G034082P04U q11EdgeS001G034082Y q11EdgeS001G034082P04LogArgument q11EdgeS001G034082P04AtanArgument q11EdgeS001G034082P04LogValue q11EdgeS001G034082P04AtanValue q11EdgeS001G034082P04
    q11EdgeS001G034082P04LogArgument_exact q11EdgeS001G034082P04AtanArgument_exact q11EdgeS001G034082P04LogValue_exact q11EdgeS001G034082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P04U = N3.frac (330690875002180002179) (200654437900266605000) := rfl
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
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (330690875002180002179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330690875002180002179 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P04LogValue.lo = N3.frac (1105511240669) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G034082P04LogValue.hi = N3.frac (138188905295) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1105511240669 : Int) * (2199023255552 : Int) = (1105511240669 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.lo) = N3.frac (1105511240669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (138188905295 : Int) * (274877906944 : Int) = (138188905295 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.hi) = N3.frac (138188905295) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P04AtanValue.lo = N3.frac (1640181534955) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G034082P04AtanValue.hi = N3.frac (1640181534957) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1105511240669 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1093512014883 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1093512014883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (330690875002180002179 : Int) * (-1093512014883 : Int) * (441243775272400884815846440960000 : Int) = (-361614445027056151200207620430057 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.lo) - (1 : Rat))) = N3.frac (-361614445027056151200207620430057) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (1640181534955 : Int) * (344721699431563191262380032 : Int) = (67142366727717190135078125 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P04AtanValue.lo) = N3.frac (67142366727717190135078125) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-361614445027056151200207620430057 : Int) * 344721699431563191262380032 + (67142366727717190135078125 : Int) * 441243775272400884815846440960000) * (441243775272400884815846440960000 : Int) = (-275672215615578147827307620430057 : Int) * 441243775272400884815846440960000 * 344721699431563191262380032 := rfl
  have hBridge57 : ((q11EdgeS001G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P04AtanValue.lo)) = N3.frac (-275672215615578147827307620430057) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((138188905295 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136689001649 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.hi) - (1 : Rat)) = N3.frac (-136689001649) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (330690875002180002179 : Int) * (-136689001649 : Int) * (55155471909050110601980805120000 : Int) = (-45201805558482235196440154593171 : Int) * 200654437900266605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.hi) - (1 : Rat))) = N3.frac (-45201805558482235196440154593171) (55155471909050110601980805120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (1640181534957 : Int) * (344721699431563191262380032 : Int) = (67142366727799062007546875 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P04AtanValue.hi) = N3.frac (67142366727799062007546875) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-45201805558482235196440154593171 : Int) * 344721699431563191262380032 + (67142366727799062007546875 : Int) * 55155471909050110601980805120000) * (55155471909050110601980805120000 : Int) = (-34459026882034385275232654593171 : Int) * 55155471909050110601980805120000 * 344721699431563191262380032 := rfl
  have hBridge77 : ((q11EdgeS001G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P04AtanValue.hi)) = N3.frac (-34459026882034385275232654593171) (55155471909050110601980805120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441243775272400884815846440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-686932764858 : Int) * 441243775272400884815846440960000 ≤ (-275672215615578147827307620430057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151576725376826377670734557216768 rfl
  have hInt80 : (-275672215615578147827307620430057 : Int) * 1099511627776 < ((-686932764858 : Int)+1) * 441243775272400884815846440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289667049895574507145111883743231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P04AtanValue.lo))) = N3.frac (-686932764858) 1099511627776 := root129_rdn_cert (-686932764858 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55155471909050110601980805120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-686932763463 : Int)-1) * 55155471909050110601980805120000 < (-34459026882034385275232654593171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2247262698937224518230872162303 rfl
  have hInt84 : (-34459026882034385275232654593171 : Int) * 1099511627776 ≤ (-686932763463 : Int) * 55155471909050110601980805120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52908209210112886083749932957696 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P04AtanValue.hi))) = N3.frac (-686932763463) 1099511627776 := root129_rup_cert (-686932763463 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P04.g.lo = N3.frac (-343466382429) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-686932764858 : Int) * 549755813888 = (-343466382429 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P04AtanValue.lo))) = q11EdgeS001G034082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P04.g.hi = N3.frac (-686932763463) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-686932763463 : Int) * 1099511627776 = (-686932763463 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P04AtanValue.hi))) = q11EdgeS001G034082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P04.l.lo = N3.frac (1105511240669) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1105511240669 : Int) * 2199023255552 = (1105511240669 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.lo) = q11EdgeS001G034082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P04.l.hi = N3.frac (138188905295) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (138188905295 : Int) * 274877906944 = (138188905295 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P04LogValue.hi) = q11EdgeS001G034082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P04.a.lo = N3.frac (1640181534955) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1640181534955 : Int) * 1099511627776 = (1640181534955 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G034082P04AtanValue.lo = q11EdgeS001G034082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P04.a.hi = N3.frac (1640181534957) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1640181534957 : Int) * 1099511627776 = (1640181534957 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G034082P04AtanValue.hi = q11EdgeS001G034082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P04_exact : edge (q11EdgeS001G034082X - pinnedEdge 4) q11EdgeS001G034082Y = q11EdgeS001G034082P04 := by
  rw [q11EdgeS001G034082P04U_exact]
  exact q11EdgeS001G034082P04AtU_exact

end Li2Lean.P0.Q11Data
end
