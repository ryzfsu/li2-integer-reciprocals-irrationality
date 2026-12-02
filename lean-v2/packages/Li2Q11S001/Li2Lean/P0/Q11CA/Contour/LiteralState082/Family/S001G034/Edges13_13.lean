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
def q11EdgeS001G034082F04U : Rat := ((1384126673978579678429 : Rat) / 200654437900266605000)
def q11EdgeS001G034082F04LogArgument : Rat := ((1916493037177563019752401460468205047908041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082F04AtanArgument : Rat := ((1384126673978579678429 : Rat) / 26198999190000000000)
theorem q11EdgeS001G034082F04U_exact : q11EdgeS001G034082X + frequencyEdge 4 = q11EdgeS001G034082F04U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 2 + (9 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (1384126673978579678429 : Int) * 200654437900266605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G034082X + frequencyEdge 4) = N3.frac (1384126673978579678429) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082F04U = N3.frac (1384126673978579678429) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1384126673978579678429 : Int) * 200654437900266605000 = (1384126673978579678429 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X + frequencyEdge 4) = q11EdgeS001G034082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082F04LogArgument_exact : q11EdgeS001G034082F04U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082F04LogArgument := by
  have hBridge1 : q11EdgeS001G034082F04U = N3.frac (1384126673978579678429) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1384126673978579678429 : Int) * (1384126673978579678429 : Int) * (40262203449071947362832730078226025000000 : Int) = (1915806649619005399096301460468205047908041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082F04U * q11EdgeS001G034082F04U) = N3.frac (1915806649619005399096301460468205047908041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04U ^ 2) = (q11EdgeS001G034082F04U * q11EdgeS001G034082F04U) := pow_two q11EdgeS001G034082F04U
  have hBridge8 : (q11EdgeS001G034082F04U ^ 2) = N3.frac (1915806649619005399096301460468205047908041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1915806649619005399096301460468205047908041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (1916493037177563019752401460468205047908041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082F04U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (1916493037177563019752401460468205047908041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082F04LogArgument = N3.frac (1916493037177563019752401460468205047908041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1916493037177563019752401460468205047908041 : Int) * 40262203449071947362832730078226025000000 = (1916493037177563019752401460468205047908041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082F04U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082F04AtanArgument_exact : q11EdgeS001G034082F04U / q11EdgeS001G034082Y = q11EdgeS001G034082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G034082F04U = N3.frac (1384126673978579678429) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1384126673978579678429 : Int) * 40130887580053321 * (26198999190000000000 : Int) = (1384126673978579678429 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082F04U / q11EdgeS001G034082Y) = N3.frac (1384126673978579678429) (26198999190000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082F04AtanArgument = N3.frac (1384126673978579678429) (26198999190000000000) := rfl
  have hInt10 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1384126673978579678429 : Int) * 26198999190000000000 = (1384126673978579678429 : Int) * 26198999190000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082F04U / q11EdgeS001G034082Y) = q11EdgeS001G034082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082F04LogK : Int := 6
def q11EdgeS001G034082F04LogDown : Rat := ((102220869855 : Rat) / 137438953472)
def q11EdgeS001G034082F04LogUp : Rat := ((817766958841 : Rat) / 1099511627776)
def q11EdgeS001G034082F04LogY : Rat := ((-35218083617 : Rat) / 239659823327)
theorem q11EdgeS001G034082F04LogK_exact : logRed q11EdgeS001G034082F04LogArgument = q11EdgeS001G034082F04LogK := by
  have hBridge1 : q11EdgeS001G034082F04LogArgument = N3.frac (1916493037177563019752401460468205047908041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2403557966852494979390640751826085570439 : Int) * 1916493037177563019752401460468205047908041 + (114410084727532343381316109969292748244364 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082F04LogArgument.num = (1916493037177563019752401460468205047908041 : Int) ∧ q11EdgeS001G034082F04LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (-2403557966852494979390640751826085570439) (114410084727532343381316109969292748244364) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1916493037177563019752401460468205047908041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1916493037177563019752401460468205047908041 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1916493037177563019752401460468205047908041 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2576781020740604631221294725006465600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1916493037177563019752401460468205047908041 : Int) * 1 * (2576781020740604631221294725006465600000000 : Int) = (1916493037177563019752401460468205047908041 : Int) * 40262203449071947362832730078226025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082F04LogArgument / pow2z (6 : Int)) = N3.frac (1916493037177563019752401460468205047908041) (2576781020740604631221294725006465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2576781020740604631221294725006465600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2576781020740604631221294725006465599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1916493037177563019752401460468205047908041 : Int) * 3 ≤ (4 : Int) * 2576781020740604631221294725006465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4557644971429729465627974518621247256275877 rfl
  have hBridge42 : (q11EdgeS001G034082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2576781020740604631221294725006465600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2576781020740604631221294725006465599999999 rfl
  have hInt45 : (2 : Int) * 2576781020740604631221294725006465600000000 ≤ (1916493037177563019752401460468205047908041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595917070051479796814614931391683943724123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G034082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1916493037177563019752401460468205047908041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS001G034082F04LogDown_exact : rdn (q11EdgeS001G034082F04LogArgument / pow2z q11EdgeS001G034082F04LogK) = q11EdgeS001G034082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogArgument = N3.frac (1916493037177563019752401460468205047908041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2576781020740604631221294725006465600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1916493037177563019752401460468205047908041 : Int) * 1 * (2576781020740604631221294725006465600000000 : Int) = (1916493037177563019752401460468205047908041 : Int) * 40262203449071947362832730078226025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F04LogArgument / pow2z q11EdgeS001G034082F04LogK) = N3.frac (1916493037177563019752401460468205047908041) (2576781020740604631221294725006465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2576781020740604631221294725006465600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817766958840 : Int) * 2576781020740604631221294725006465600000000 ≤ (1916493037177563019752401460468205047908041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797186816127067968564374269234319469346816 rfl
  have hInt18 : (1916493037177563019752401460468205047908041 : Int) * 1099511627776 < ((817766958840 : Int)+1) * 2576781020740604631221294725006465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1779594204613536662656920455772146130653183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082F04LogArgument / pow2z q11EdgeS001G034082F04LogK)) = N3.frac (817766958840) 1099511627776 := root129_rdn_cert (817766958840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F04LogDown = N3.frac (102220869855) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817766958840 : Int) * 137438953472 = (102220869855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082F04LogArgument / pow2z q11EdgeS001G034082F04LogK)) = q11EdgeS001G034082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F04LogUp_exact : rup (q11EdgeS001G034082F04LogArgument / pow2z q11EdgeS001G034082F04LogK) = q11EdgeS001G034082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G034082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G034082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogArgument = N3.frac (1916493037177563019752401460468205047908041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2576781020740604631221294725006465600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1916493037177563019752401460468205047908041 : Int) * 1 * (2576781020740604631221294725006465600000000 : Int) = (1916493037177563019752401460468205047908041 : Int) * 40262203449071947362832730078226025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F04LogArgument / pow2z q11EdgeS001G034082F04LogK) = N3.frac (1916493037177563019752401460468205047908041) (2576781020740604631221294725006465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2576781020740604631221294725006465600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817766958841 : Int)-1) * 2576781020740604631221294725006465600000000 < (1916493037177563019752401460468205047908041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797186816127067968564374269234319469346815 rfl
  have hInt18 : (1916493037177563019752401460468205047908041 : Int) * 1099511627776 ≤ (817766958841 : Int) * 2576781020740604631221294725006465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1779594204613536662656920455772146130653184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082F04LogArgument / pow2z q11EdgeS001G034082F04LogK)) = N3.frac (817766958841) 1099511627776 := root129_rup_cert (817766958841 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082F04LogUp = N3.frac (817766958841) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817766958841 : Int) * 1099511627776 = (817766958841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082F04LogArgument / pow2z q11EdgeS001G034082F04LogK)) = q11EdgeS001G034082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082F04LogY_exact : logCoordinate q11EdgeS001G034082F04LogDown = q11EdgeS001G034082F04LogY := by
  have hBridge1 : q11EdgeS001G034082F04LogDown = N3.frac (102220869855) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102220869855 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35218083617 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082F04LogDown - (1 : Rat)) = N3.frac (-35218083617) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102220869855 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239659823327 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082F04LogDown + (1 : Rat)) = N3.frac (239659823327) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35218083617 : Int) * 137438953472 * (239659823327 : Int) = (-35218083617 : Int) * 137438953472 * (239659823327 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082F04LogDown - (1 : Rat)) / (q11EdgeS001G034082F04LogDown + (1 : Rat))) = N3.frac (-35218083617) (239659823327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082F04LogDown = ((q11EdgeS001G034082F04LogDown - (1 : Rat)) / (q11EdgeS001G034082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082F04LogDown = N3.frac (-35218083617) (239659823327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt23 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35218083617 : Int) * 239659823327 = (-35218083617 : Int) * 239659823327 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082F04LogDown = q11EdgeS001G034082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082F04LogH0 : Rat := ((2181781935251823841099101902607319367565525313650307761550368507491862964695118234718560888868519912870421729024415852 : Rat) / 2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785)
def q11EdgeS001G034082F04LogH1 : Rat := ((12735671716162816682984117745089495710039579862727875789263491184973458653852816408282905356003 : Rat) / 37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665)
def q11EdgeS001G034082F04LogH2 : Rat := ((133372119829722321791965793300909539073349973651045663977253267916705632 : Rat) / 656560343922900923268006583042711715613933393136903387470597402066893385)
def q11EdgeS001G034082F04LogH3 : Rat := ((332182337538890193180826464793192448958949188719 : Rat) / 2286199755241374299425605013996092139507434799413)
def q11EdgeS001G034082F04LogH4 : Rat := ((642967960811303421062420 : Rat) / 5686246260795756481543971)
def q11EdgeS001G034082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F04LogP1 : Rat := ((1240313413654003802689 : Rat) / 57436830917128853348929)
def q11EdgeS001G034082F04LogP2 : Rat := ((1538377364090047946684065309045672443630721 : Rat) / 3298989545802848916920064955261316218625447041)
def q11EdgeS001G034082F04LogP3 : Rat := ((1908070079942575654170926707529052801637165442874363531662808769 : Rat) / 189483504739653946109092808958935560061741239000549318173332583569089)
def q11EdgeS001G034082F04LogP4 : Rat := ((2366604914344643941714998494569070127366915717314133766630286457622779387240614979841 : Rat) / 10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681)
def q11EdgeS001G034082F04LogP5 : Rat := ((2935331820081146599062175118290160425624886114285912891120561746364015605177132788230204390775951076592449 : Rat) / 625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649)
def q11EdgeS001G034082F04LogP6 : Rat := ((3640731429972067047723242468512089770329738468196802953621981412686645940122402963141993516539364612024581388720522142263295361 : Rat) / 35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921)
theorem q11EdgeS001G034082F04LogH6_exact : hsum (q11EdgeS001G034082F04LogY ^ 2) 6 0 = q11EdgeS001G034082F04LogH6 := by
  have hBridge1 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt2 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge6 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge8 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082F04LogH5_exact : hsum (q11EdgeS001G034082F04LogY ^ 2) 5 1 = q11EdgeS001G034082F04LogH5 := by
  have hBridge1 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt2 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge6 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge8 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1240313413654003802689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57436830917128853348929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH6)) = q11EdgeS001G034082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 5 0 q11EdgeS001G034082F04LogH6 q11EdgeS001G034082F04LogH5 q11EdgeS001G034082F04LogH6_exact hBridge32
theorem q11EdgeS001G034082F04LogH4_exact : hsum (q11EdgeS001G034082F04LogY ^ 2) 4 2 = q11EdgeS001G034082F04LogH4 := by
  have hBridge1 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt2 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge6 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge8 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogH4 = N3.frac (642967960811303421062420) (5686246260795756481543971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (631805140088417386838219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1240313413654003802689 : Int) * (1 : Int) * (631805140088417386838219 : Int) = (1240313413654003802689 : Int) * 57436830917128853348929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH5) = N3.frac (1240313413654003802689) (631805140088417386838219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (631805140088417386838219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5686246260795756481543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 631805140088417386838219 + (1240313413654003802689 : Int) * 9) * (5686246260795756481543971 : Int) = (642967960811303421062420 : Int) * 9 * 631805140088417386838219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH5)) = N3.frac (642967960811303421062420) (5686246260795756481543971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5686246260795756481543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5686246260795756481543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (642967960811303421062420 : Int) * 5686246260795756481543971 = (642967960811303421062420 : Int) * 5686246260795756481543971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH5)) = q11EdgeS001G034082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 4 1 q11EdgeS001G034082F04LogH5 q11EdgeS001G034082F04LogH4 q11EdgeS001G034082F04LogH5_exact hBridge32
theorem q11EdgeS001G034082F04LogH3_exact : hsum (q11EdgeS001G034082F04LogY ^ 2) 3 3 = q11EdgeS001G034082F04LogH3 := by
  have hBridge1 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt2 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge6 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge8 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogH3 = N3.frac (332182337538890193180826464793192448958949188719) (2286199755241374299425605013996092139507434799413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F04LogH4 = N3.frac (642967960811303421062420) (5686246260795756481543971) := rfl
  have hInt19 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5686246260795756481543971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326599965034482042775086430570870305643919257059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1240313413654003802689 : Int) * (642967960811303421062420 : Int) * (326599965034482042775086430570870305643919257059 : Int) = (797481786344021486534290603188877616432847380 : Int) * 57436830917128853348929 * 5686246260795756481543971 := rfl
  have hBridge23 : ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH4) = N3.frac (797481786344021486534290603188877616432847380) (326599965034482042775086430570870305643919257059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326599965034482042775086430570870305643919257059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2286199755241374299425605013996092139507434799413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326599965034482042775086430570870305643919257059 + (797481786344021486534290603188877616432847380 : Int) * 7) * (2286199755241374299425605013996092139507434799413 : Int) = (332182337538890193180826464793192448958949188719 : Int) * 7 * 326599965034482042775086430570870305643919257059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH4)) = N3.frac (332182337538890193180826464793192448958949188719) (2286199755241374299425605013996092139507434799413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2286199755241374299425605013996092139507434799413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2286199755241374299425605013996092139507434799413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (332182337538890193180826464793192448958949188719 : Int) * 2286199755241374299425605013996092139507434799413 = (332182337538890193180826464793192448958949188719 : Int) * 2286199755241374299425605013996092139507434799413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH4)) = q11EdgeS001G034082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 3 2 q11EdgeS001G034082F04LogH4 q11EdgeS001G034082F04LogH3 q11EdgeS001G034082F04LogH4_exact hBridge32
theorem q11EdgeS001G034082F04LogH2_exact : hsum (q11EdgeS001G034082F04LogY ^ 2) 2 4 = q11EdgeS001G034082F04LogH2 := by
  have hBridge1 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt2 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge6 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge8 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogH2 = N3.frac (133372119829722321791965793300909539073349973651045663977253267916705632) (656560343922900923268006583042711715613933393136903387470597402066893385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F04LogH3 = N3.frac (332182337538890193180826464793192448958949188719) (2286199755241374299425605013996092139507434799413) := rfl
  have hInt19 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2286199755241374299425605013996092139507434799413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131312068784580184653601316608542343122786678627380677494119480413378677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1240313413654003802689 : Int) * (332182337538890193180826464793192448958949188719 : Int) * (131312068784580184653601316608542343122786678627380677494119480413378677 : Int) = (412010209028427427672895338473439190112659004732997296626757500665391 : Int) * 57436830917128853348929 * 2286199755241374299425605013996092139507434799413 := rfl
  have hBridge23 : ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH3) = N3.frac (412010209028427427672895338473439190112659004732997296626757500665391) (131312068784580184653601316608542343122786678627380677494119480413378677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131312068784580184653601316608542343122786678627380677494119480413378677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (656560343922900923268006583042711715613933393136903387470597402066893385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131312068784580184653601316608542343122786678627380677494119480413378677 + (412010209028427427672895338473439190112659004732997296626757500665391 : Int) * 5) * (656560343922900923268006583042711715613933393136903387470597402066893385 : Int) = (133372119829722321791965793300909539073349973651045663977253267916705632 : Int) * 5 * 131312068784580184653601316608542343122786678627380677494119480413378677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH3)) = N3.frac (133372119829722321791965793300909539073349973651045663977253267916705632) (656560343922900923268006583042711715613933393136903387470597402066893385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (656560343922900923268006583042711715613933393136903387470597402066893385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (656560343922900923268006583042711715613933393136903387470597402066893385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133372119829722321791965793300909539073349973651045663977253267916705632 : Int) * 656560343922900923268006583042711715613933393136903387470597402066893385 = (133372119829722321791965793300909539073349973651045663977253267916705632 : Int) * 656560343922900923268006583042711715613933393136903387470597402066893385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH3)) = q11EdgeS001G034082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 2 3 q11EdgeS001G034082F04LogH3 q11EdgeS001G034082F04LogH2 q11EdgeS001G034082F04LogH3_exact hBridge32
theorem q11EdgeS001G034082F04LogH1_exact : hsum (q11EdgeS001G034082F04LogY ^ 2) 1 5 = q11EdgeS001G034082F04LogH1 := by
  have hBridge1 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt2 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge6 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge8 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogH1 = N3.frac (12735671716162816682984117745089495710039579862727875789263491184973458653852816408282905356003) (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F04LogH2 = N3.frac (133372119829722321791965793300909539073349973651045663977253267916705632) (656560343922900923268006583042711715613933393136903387470597402066893385) := rfl
  have hInt19 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (656560343922900923268006583042711715613933393136903387470597402066893385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1240313413654003802689 : Int) * (133372119829722321791965793300909539073349973651045663977253267916705632 : Int) * (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 : Int) = (165423229232273745325408750687195407999728963358953630572399972457481103357019620237423044448 : Int) * 57436830917128853348929 * 656560343922900923268006583042711715613933393136903387470597402066893385 := rfl
  have hBridge23 : ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH2) = N3.frac (165423229232273745325408750687195407999728963358953630572399972457481103357019620237423044448) (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 + (165423229232273745325408750687195407999728963358953630572399972457481103357019620237423044448 : Int) * 3) * (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 : Int) = (12735671716162816682984117745089495710039579862727875789263491184973458653852816408282905356003 : Int) * 3 * 37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH2)) = N3.frac (12735671716162816682984117745089495710039579862727875789263491184973458653852816408282905356003) (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12735671716162816682984117745089495710039579862727875789263491184973458653852816408282905356003 : Int) * 37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 = (12735671716162816682984117745089495710039579862727875789263491184973458653852816408282905356003 : Int) * 37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH2)) = q11EdgeS001G034082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 1 4 q11EdgeS001G034082F04LogH2 q11EdgeS001G034082F04LogH1 q11EdgeS001G034082F04LogH2_exact hBridge32
theorem q11EdgeS001G034082F04LogH0_exact : hsum (q11EdgeS001G034082F04LogY ^ 2) 0 6 = q11EdgeS001G034082F04LogH0 := by
  have hBridge1 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt2 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge6 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge8 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082F04LogH0 = N3.frac (2181781935251823841099101902607319367565525313650307761550368507491862964695118234718560888868519912870421729024415852) (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082F04LogH1 = N3.frac (12735671716162816682984117745089495710039579862727875789263491184973458653852816408282905356003) (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665) := rfl
  have hInt19 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1240313413654003802689 : Int) * (12735671716162816682984117745089495710039579862727875789263491184973458653852816408282905356003 : Int) * (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 : Int) = (15796224461450648155934594879342638820048303815621320455345408890911425250943244974176028703589655867978047313692067 : Int) * 57436830917128853348929 * 37710745460791628812976126983206900906119552698106766476073273637547932651487390364136446934665 := rfl
  have hBridge23 : ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH1) = N3.frac (15796224461450648155934594879342638820048303815621320455345408890911425250943244974176028703589655867978047313692067) (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 + (15796224461450648155934594879342638820048303815621320455345408890911425250943244974176028703589655867978047313692067 : Int) * 1) * (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 : Int) = (2181781935251823841099101902607319367565525313650307761550368507491862964695118234718560888868519912870421729024415852 : Int) * 1 * 2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH1)) = N3.frac (2181781935251823841099101902607319367565525313650307761550368507491862964695118234718560888868519912870421729024415852) (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2181781935251823841099101902607319367565525313650307761550368507491862964695118234718560888868519912870421729024415852 : Int) * 2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 = (2181781935251823841099101902607319367565525313650307761550368507491862964695118234718560888868519912870421729024415852 : Int) * 2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082F04LogY ^ 2) * q11EdgeS001G034082F04LogH1)) = q11EdgeS001G034082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 0 5 q11EdgeS001G034082F04LogH1 q11EdgeS001G034082F04LogH0 q11EdgeS001G034082F04LogH1_exact hBridge32
theorem q11EdgeS001G034082F04LogP0_exact : (q11EdgeS001G034082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F04LogP0 := by
  have hBridge1 : q11EdgeS001G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082F04LogP1_exact : (q11EdgeS001G034082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F04LogP1 := by
  have hBridge1 : q11EdgeS001G034082F04LogP1 = N3.frac (1240313413654003802689) (57436830917128853348929) := rfl
  have hBridge2 : q11EdgeS001G034082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt4 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge8 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge10 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1240313413654003802689 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 1 * 57436830917128853348929 := rfl
  have hBridge15 : (q11EdgeS001G034082F04LogP0 * (q11EdgeS001G034082F04LogY ^ 2)) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1240313413654003802689 : Int) * 57436830917128853348929 = (1240313413654003802689 : Int) * 57436830917128853348929 := rfl
  have hBridge19 : (q11EdgeS001G034082F04LogP0 * (q11EdgeS001G034082F04LogY ^ 2)) = q11EdgeS001G034082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 0 q11EdgeS001G034082F04LogP0 q11EdgeS001G034082F04LogP1 q11EdgeS001G034082F04LogP0_exact hBridge19
theorem q11EdgeS001G034082F04LogP2_exact : (q11EdgeS001G034082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F04LogP2 := by
  have hBridge1 : q11EdgeS001G034082F04LogP2 = N3.frac (1538377364090047946684065309045672443630721) (3298989545802848916920064955261316218625447041) := rfl
  have hBridge2 : q11EdgeS001G034082F04LogP1 = N3.frac (1240313413654003802689) (57436830917128853348929) := rfl
  have hBridge3 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt4 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge8 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge10 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge9.trans hBridge8
  have hInt11 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3298989545802848916920064955261316218625447041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1240313413654003802689 : Int) * (1240313413654003802689 : Int) * (3298989545802848916920064955261316218625447041 : Int) = (1538377364090047946684065309045672443630721 : Int) * 57436830917128853348929 * 57436830917128853348929 := rfl
  have hBridge15 : (q11EdgeS001G034082F04LogP1 * (q11EdgeS001G034082F04LogY ^ 2)) = N3.frac (1538377364090047946684065309045672443630721) (3298989545802848916920064955261316218625447041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3298989545802848916920064955261316218625447041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3298989545802848916920064955261316218625447041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1538377364090047946684065309045672443630721 : Int) * 3298989545802848916920064955261316218625447041 = (1538377364090047946684065309045672443630721 : Int) * 3298989545802848916920064955261316218625447041 := rfl
  have hBridge19 : (q11EdgeS001G034082F04LogP1 * (q11EdgeS001G034082F04LogY ^ 2)) = q11EdgeS001G034082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 1 q11EdgeS001G034082F04LogP1 q11EdgeS001G034082F04LogP2 q11EdgeS001G034082F04LogP1_exact hBridge19
theorem q11EdgeS001G034082F04LogP3_exact : (q11EdgeS001G034082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F04LogP3 := by
  have hBridge1 : q11EdgeS001G034082F04LogP3 = N3.frac (1908070079942575654170926707529052801637165442874363531662808769) (189483504739653946109092808958935560061741239000549318173332583569089) := rfl
  have hBridge2 : q11EdgeS001G034082F04LogP2 = N3.frac (1538377364090047946684065309045672443630721) (3298989545802848916920064955261316218625447041) := rfl
  have hBridge3 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt4 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge8 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge10 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge9.trans hBridge8
  have hInt11 : (3298989545802848916920064955261316218625447041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189483504739653946109092808958935560061741239000549318173332583569089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1538377364090047946684065309045672443630721 : Int) * (1240313413654003802689 : Int) * (189483504739653946109092808958935560061741239000549318173332583569089 : Int) = (1908070079942575654170926707529052801637165442874363531662808769 : Int) * 3298989545802848916920064955261316218625447041 * 57436830917128853348929 := rfl
  have hBridge15 : (q11EdgeS001G034082F04LogP2 * (q11EdgeS001G034082F04LogY ^ 2)) = N3.frac (1908070079942575654170926707529052801637165442874363531662808769) (189483504739653946109092808958935560061741239000549318173332583569089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189483504739653946109092808958935560061741239000549318173332583569089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189483504739653946109092808958935560061741239000549318173332583569089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1908070079942575654170926707529052801637165442874363531662808769 : Int) * 189483504739653946109092808958935560061741239000549318173332583569089 = (1908070079942575654170926707529052801637165442874363531662808769 : Int) * 189483504739653946109092808958935560061741239000549318173332583569089 := rfl
  have hBridge19 : (q11EdgeS001G034082F04LogP2 * (q11EdgeS001G034082F04LogY ^ 2)) = q11EdgeS001G034082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 2 q11EdgeS001G034082F04LogP2 q11EdgeS001G034082F04LogP3 q11EdgeS001G034082F04LogP2_exact hBridge19
theorem q11EdgeS001G034082F04LogP4_exact : (q11EdgeS001G034082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F04LogP4 := by
  have hBridge1 : q11EdgeS001G034082F04LogP4 = N3.frac (2366604914344643941714998494569070127366915717314133766630286457622779387240614979841) (10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681) := rfl
  have hBridge2 : q11EdgeS001G034082F04LogP3 = N3.frac (1908070079942575654170926707529052801637165442874363531662808769) (189483504739653946109092808958935560061741239000549318173332583569089) := rfl
  have hBridge3 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt4 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge8 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge10 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge9.trans hBridge8
  have hInt11 : (189483504739653946109092808958935560061741239000549318173332583569089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1908070079942575654170926707529052801637165442874363531662808769 : Int) * (1240313413654003802689 : Int) * (10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681 : Int) = (2366604914344643941714998494569070127366915717314133766630286457622779387240614979841 : Int) * 189483504739653946109092808958935560061741239000549318173332583569089 * 57436830917128853348929 := rfl
  have hBridge15 : (q11EdgeS001G034082F04LogP3 * (q11EdgeS001G034082F04LogY ^ 2)) = N3.frac (2366604914344643941714998494569070127366915717314133766630286457622779387240614979841) (10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2366604914344643941714998494569070127366915717314133766630286457622779387240614979841 : Int) * 10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681 = (2366604914344643941714998494569070127366915717314133766630286457622779387240614979841 : Int) * 10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681 := rfl
  have hBridge19 : (q11EdgeS001G034082F04LogP3 * (q11EdgeS001G034082F04LogY ^ 2)) = q11EdgeS001G034082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 3 q11EdgeS001G034082F04LogP3 q11EdgeS001G034082F04LogP4 q11EdgeS001G034082F04LogP3_exact hBridge19
theorem q11EdgeS001G034082F04LogP5_exact : (q11EdgeS001G034082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F04LogP5 := by
  have hBridge1 : q11EdgeS001G034082F04LogP5 = N3.frac (2935331820081146599062175118290160425624886114285912891120561746364015605177132788230204390775951076592449) (625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649) := rfl
  have hBridge2 : q11EdgeS001G034082F04LogP4 = N3.frac (2366604914344643941714998494569070127366915717314133766630286457622779387240614979841) (10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681) := rfl
  have hBridge3 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt4 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge8 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge10 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge9.trans hBridge8
  have hInt11 : (10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2366604914344643941714998494569070127366915717314133766630286457622779387240614979841 : Int) * (1240313413654003802689 : Int) * (625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649 : Int) = (2935331820081146599062175118290160425624886114285912891120561746364015605177132788230204390775951076592449 : Int) * 10883332023316487391912302159655671257177360086033698838693585465381798745018005877095655681 * 57436830917128853348929 := rfl
  have hBridge15 : (q11EdgeS001G034082F04LogP4 * (q11EdgeS001G034082F04LogY ^ 2)) = N3.frac (2935331820081146599062175118290160425624886114285912891120561746364015605177132788230204390775951076592449) (625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2935331820081146599062175118290160425624886114285912891120561746364015605177132788230204390775951076592449 : Int) * 625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649 = (2935331820081146599062175118290160425624886114285912891120561746364015605177132788230204390775951076592449 : Int) * 625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649 := rfl
  have hBridge19 : (q11EdgeS001G034082F04LogP4 * (q11EdgeS001G034082F04LogY ^ 2)) = q11EdgeS001G034082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 4 q11EdgeS001G034082F04LogP4 q11EdgeS001G034082F04LogP5 q11EdgeS001G034082F04LogP4_exact hBridge19
theorem q11EdgeS001G034082F04LogP6_exact : (q11EdgeS001G034082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F04LogP6 := by
  have hBridge1 : q11EdgeS001G034082F04LogP6 = N3.frac (3640731429972067047723242468512089770329738468196802953621981412686645940122402963141993516539364612024581388720522142263295361) (35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921) := rfl
  have hBridge2 : q11EdgeS001G034082F04LogP5 = N3.frac (2935331820081146599062175118290160425624886114285912891120561746364015605177132788230204390775951076592449) (625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649) := rfl
  have hBridge3 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hInt4 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge8 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge10 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge9.trans hBridge8
  have hInt11 : (625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2935331820081146599062175118290160425624886114285912891120561746364015605177132788230204390775951076592449 : Int) * (1240313413654003802689 : Int) * (35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921 : Int) = (3640731429972067047723242468512089770329738468196802953621981412686645940122402963141993516539364612024581388720522142263295361 : Int) * 625104101238202941686339771350065433981378646416936923836947503203737818021406923447152917796516668687573934115649 * 57436830917128853348929 := rfl
  have hBridge15 : (q11EdgeS001G034082F04LogP5 * (q11EdgeS001G034082F04LogY ^ 2)) = N3.frac (3640731429972067047723242468512089770329738468196802953621981412686645940122402963141993516539364612024581388720522142263295361) (35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3640731429972067047723242468512089770329738468196802953621981412686645940122402963141993516539364612024581388720522142263295361 : Int) * 35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921 = (3640731429972067047723242468512089770329738468196802953621981412686645940122402963141993516539364612024581388720522142263295361 : Int) * 35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921 := rfl
  have hBridge19 : (q11EdgeS001G034082F04LogP5 * (q11EdgeS001G034082F04LogY ^ 2)) = q11EdgeS001G034082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04LogY ^ 2) 5 q11EdgeS001G034082F04LogP5 q11EdgeS001G034082F04LogP6 q11EdgeS001G034082F04LogP5_exact hBridge19
def q11EdgeS001G034082F04LogPositive : QI := ⟨((2123618254713 : Rat) / 549755813888), ((4247236509495 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082F04LogPositive_exact : logPos q11EdgeS001G034082F04LogArgument q11EdgeS001G034082F04LogK = q11EdgeS001G034082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082F04LogArgument q11EdgeS001G034082F04LogK q11EdgeS001G034082F04LogDown q11EdgeS001G034082F04LogUp q11EdgeS001G034082F04LogY q11EdgeS001G034082F04LogH0 q11EdgeS001G034082F04LogP6 q11EdgeS001G034082F04LogPositive
    q11EdgeS001G034082F04LogDown_exact q11EdgeS001G034082F04LogUp_exact q11EdgeS001G034082F04LogY_exact q11EdgeS001G034082F04LogH0_exact q11EdgeS001G034082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F04LogDown = N3.frac (102220869855) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G034082F04LogUp = N3.frac (817766958841) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082F04LogY = N3.frac (-35218083617) (239659823327) := rfl
  have hBridge7 : q11EdgeS001G034082F04LogH0 = N3.frac (2181781935251823841099101902607319367565525313650307761550368507491862964695118234718560888868519912870421729024415852) (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785) := rfl
  have hBridge8 : q11EdgeS001G034082F04LogP6 = N3.frac (3640731429972067047723242468512089770329738468196802953621981412686645940122402963141993516539364612024581388720522142263295361) (35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102220869855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102220869854 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239659823327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239659823326 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35218083617 : Int) * 1 < (0 : Int) * 239659823327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35218083616 rfl
  have hBridge16 : q11EdgeS001G034082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082F04LogY) = N3.frac (35218083617) (239659823327) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35218083617) (239659823327))
  have hInt18 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35218083617 : Int) * (2181781935251823841099101902607319367565525313650307761550368507491862964695118234718560888868519912870421729024415852 : Int) * (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 : Int) = (-76838178629758811987582291989628363803146228222666690244064975654011920837738192902019709846077378810500066938835593310316296684 : Int) * 239659823327 * 2165985710790373192943167307727976728745477009834686441095023098600951539444174989744384860164930257002443681710723785 := rfl
  have hBridge22 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0) = N3.frac (-76838178629758811987582291989628363803146228222666690244064975654011920837738192902019709846077378810500066938835593310316296684) (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-76838178629758811987582291989628363803146228222666690244064975654011920837738192902019709846077378810500066938835593310316296684 : Int) * (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 : Int) = (-153676357259517623975164583979256727606292456445333380488129951308023841675476385804039419692154757621000133877671186620632593368 : Int) * 1 * 519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) = N3.frac (-153676357259517623975164583979256727606292456445333380488129951308023841675476385804039419692154757621000133877671186620632593368) (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8604745953640987555149193742532521269552740011784351561425406122683161046012767281395692097143341783532771639260787519366565926031948787530610787167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35218083617 : Int) * (3640731429972067047723242468512089770329738468196802953621981412686645940122402963141993516539364612024581388720522142263295361 : Int) * (8604745953640987555149193742532521269552740011784351561425406122683161046012767281395692097143341783532771639260787519366565926031948787530610787167 : Int) = (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737 : Int) * 239659823327 * 35903998568422459459444103400236173326705291499575718375892091907980950950226631522929830375220160497388747368868194189339221977636289921 := rfl
  have hBridge32 : ((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) = N3.frac (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737) (8604745953640987555149193742532521269552740011784351561425406122683161046012767281395692097143341783532771639260787519366565926031948787530610787167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239659823327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35218083617 : Int) * (-35218083617 : Int) * (57436830917128853348929 : Int) = (1240313413654003802689 : Int) * 239659823327 * 239659823327 := rfl
  have hBridge37 : (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) = N3.frac (1240313413654003802689) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082F04LogY ^ 2) = (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogY) := pow_two q11EdgeS001G034082F04LogY
  have hBridge39 : (q11EdgeS001G034082F04LogY ^ 2) = N3.frac (1240313413654003802689) (57436830917128853348929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57436830917128853348929 - (1240313413654003802689 : Int) * 1) * (57436830917128853348929 : Int) = (56196517503474849546240 : Int) * 1 * 57436830917128853348929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2)) = N3.frac (56196517503474849546240) (57436830917128853348929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8604745953640987555149193742532521269552740011784351561425406122683161046012767281395692097143341783532771639260787519366565926031948787530610787167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57436830917128853348929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8418931700713548542535830531925408177116833492672818262172327330138683813128556402611123632816295157858315170509253988298520464192280503871099371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56196517503474849546240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737 : Int) * 57436830917128853348929 * (8418931700713548542535830531925408177116833492672818262172327330138683813128556402611123632816295157858315170509253988298520464192280503871099371520 : Int) = (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737 : Int) * 8604745953640987555149193742532521269552740011784351561425406122683161046012767281395692097143341783532771639260787519366565926031948787530610787167 * (56196517503474849546240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))) = N3.frac (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737) (8418931700713548542535830531925408177116833492672818262172327330138683813128556402611123632816295157858315170509253988298520464192280503871099371520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8418931700713548542535830531925408177116833492672818262172327330138683813128556402611123632816295157858315170509253988298520464192280503871099371520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737 : Int) * (4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760 : Int) = (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737 : Int) * 1 * 8418931700713548542535830531925408177116833492672818262172327330138683813128556402611123632816295157858315170509253988298520464192280503871099371520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2)))) = N3.frac (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737) (4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G034082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G034082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G034082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817766958841 : Int) * 137438953472 - (102220869855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G034082F04LogUp - q11EdgeS001G034082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817766958840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102220869855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (817766958840 : Int) = (1 : Int) * 1099511627776 * (102220869855 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082F04LogUp - q11EdgeS001G034082F04LogDown) / q11EdgeS001G034082F04LogDown) = N3.frac (1) (817766958840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-153676357259517623975164583979256727606292456445333380488129951308023841675476385804039419692154757621000133877671186620632593368 : Int) * 4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760 - (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737 : Int) * 519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695) * (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) = (-287869203383109937806314499292698766163707530776468576832453392260834757831413976002213959132312695021012230451264173978436766062040513208881866814791 : Int) * 519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 * 4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) = N3.frac (-287869203383109937806314499292698766163707530776468576832453392260834757831413976002213959132312695021012230451264173978436766062040513208881866814791) (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-287869203383109937806314499292698766163707530776468576832453392260834757831413976002213959132312695021012230451264173978436766062040513208881866814791 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560) * (92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 : Int) = (358216574229106398122637516053315877450454640011310463605952051447452518190233151720459658298555937263603158782119660682003080222479847369767051036771780415202751337 : Int) * 972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) + ((q11EdgeS001G034082F04LogK : Rat) * L2.lo)) = N3.frac (358216574229106398122637516053315877450454640011310463605952051447452518190233151720459658298555937263603158782119660682003080222479847369767051036771780415202751337) (92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-153676357259517623975164583979256727606292456445333380488129951308023841675476385804039419692154757621000133877671186620632593368 : Int) * 4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760 + (128219583927796237261047482730424267106883055034696501632731514401218081338504362770903296709555215378332471007381329450128705653666200737 : Int) * 519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695) * (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) = (-287869203323872490031672637678094829142251519373088605406423608506512798178051222423824943532155371941197720946474572373026591856081051196888082074297 : Int) * 519099752776827356953156360121889144586308422527321193949275628229688146817279649821411312477420785474482357366059483434396732695 * 4209465850356774271267915265962704088558416746336409131086163665069341906564278201305561816408147578929157585254626994149260232096140251935549685760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) = N3.frac (-287869203323872490031672637678094829142251519373088605406423608506512798178051222423824943532155371941197720946474572373026591856081051196888082074297) (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817766958840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-287869203323872490031672637678094829142251519373088605406423608506512798178051222423824943532155371941197720946474572373026591856081051196888082074297 : Int) * 817766958840 + (1 : Int) * 972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560) * (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) = (-287869203322683414585518953046227135931212632733229613340224038269446231828111827774833443487531748566448409473384687803737946425818977741733799971513 : Int) * 972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 * 817766958840 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) + ((q11EdgeS001G034082F04LogUp - q11EdgeS001G034082F04LogDown) / q11EdgeS001G034082F04LogDown)) = N3.frac (-287869203322683414585518953046227135931212632733229613340224038269446231828111827774833443487531748566448409473384687803737946425818977741733799971513) (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-287869203322683414585518953046227135931212632733229613340224038269446231828111827774833443487531748566448409473384687803737946425818977741733799971513 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560) * (92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 : Int) = (358216574234869120445733778595569955301985881294904907056781683214898157710781740574979180348200315548207548893606208029939198543839906009392499409132319888658435223 : Int) * 972386611432414856662888426437384644456994268403710509280903806631017980416348264501584779590282090732635402193818835648479113614208398197111977410560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) + ((q11EdgeS001G034082F04LogUp - q11EdgeS001G034082F04LogDown) / q11EdgeS001G034082F04LogDown)) + ((q11EdgeS001G034082F04LogK : Rat) * L2.hi)) = N3.frac (358216574234869120445733778595569955301985881294904907056781683214898157710781740574979180348200315548207548893606208029939198543839906009392499409132319888658435223) (92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247236509426 : Int) * 92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 ≤ (358216574229106398122637516053315877450454640011310463605952051447452518190233151720459658298555937263603158782119660682003080222479847369767051036771780415202751337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50590277961477688128095598944096067950464615880963367187790178200191544353604490455060805472367395340562676597609875207988604789658129802730060541214259618630336512 rfl
  have hInt115 : (358216574229106398122637516053315877450454640011310463605952051447452518190233151720459658298555937263603158782119660682003080222479847369767051036771780415202751337 : Int) * 1099511627776 < ((4247236509426 : Int)+1) * 92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42143735732562119826968070874532686136696855333684928146158320204408406476506847635986937332186789642942133944860945757633258920192982391055795458785740381369663487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) + ((q11EdgeS001G034082F04LogK : Rat) * L2.lo))) = N3.frac (4247236509426) 1099511627776 := root129_rdn_cert (4247236509426 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247236509495 : Int)-1) * 92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 < (358216574234869120445733778595569955301985881294904907056781683214898157710781740574979180348200315548207548893606208029939198543839906009392499409132319888658435223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80857548655434575359403169988284747866222736135350326758127281519090019838564443437828544395562388138527349364931339127236617565171415473278376549975192913783554047 rfl
  have hInt119 : (358216574234869120445733778595569955301985881294904907056781683214898157710781740574979180348200315548207548893606208029939198543839906009392499409132319888658435223 : Int) * 1099511627776 ≤ (4247236509495 : Int) * 92734013694039807955063669818628754087161471214648295333948498404599950830111338091047742804554184983504810542470820965621863709851112193785856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11876465038605232595660499830344006220938735079297968575821216885509930991546894653219198408991796844977461177539481838385246144679696720507479450024807086216445952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) + ((q11EdgeS001G034082F04LogUp - q11EdgeS001G034082F04LogDown) / q11EdgeS001G034082F04LogDown)) + ((q11EdgeS001G034082F04LogK : Rat) * L2.hi))) = N3.frac (4247236509495) 1099511627776 := root129_rup_cert (4247236509495 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082F04LogPositive.lo = N3.frac (2123618254713) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G034082F04LogPositive.hi = N3.frac (4247236509495) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247236509426 : Int) * 549755813888 = (2123618254713 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) + ((q11EdgeS001G034082F04LogK : Rat) * L2.lo))) = q11EdgeS001G034082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247236509495 : Int) * 1099511627776 = (4247236509495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082F04LogY * q11EdgeS001G034082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082F04LogY) * q11EdgeS001G034082F04LogP6) / ((1 : Rat) - (q11EdgeS001G034082F04LogY ^ 2))))) + ((q11EdgeS001G034082F04LogUp - q11EdgeS001G034082F04LogDown) / q11EdgeS001G034082F04LogDown)) + ((q11EdgeS001G034082F04LogK : Rat) * L2.hi))) = q11EdgeS001G034082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082F04LogValue : QI := ⟨((2123618254713 : Rat) / 549755813888), ((4247236509495 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082F04LogValue_exact : logI q11EdgeS001G034082F04LogArgument = q11EdgeS001G034082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082F04LogArgument q11EdgeS001G034082F04LogK q11EdgeS001G034082F04LogPositive q11EdgeS001G034082F04LogValue q11EdgeS001G034082F04LogK_exact q11EdgeS001G034082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F04LogArgument = N3.frac (1916493037177563019752401460468205047908041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (1916493037177563019752401460468205047908041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916493037177563019752401460468205047908040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F04LogPositive.lo = N3.frac (2123618254713) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G034082F04LogPositive.hi = N3.frac (4247236509495) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G034082F04LogValue.lo = N3.frac (2123618254713) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G034082F04LogValue.hi = N3.frac (4247236509495) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2123618254713 : Int) * 549755813888 = (2123618254713 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G034082F04LogPositive.lo = q11EdgeS001G034082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247236509495 : Int) * 1099511627776 = (4247236509495 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G034082F04LogPositive.hi = q11EdgeS001G034082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082F04AtanMagnitude : Rat := ((1384126673978579678429 : Rat) / 26198999190000000000)
def q11EdgeS001G034082F04AtanReduced : Rat := ((26198999190000000000 : Rat) / 1384126673978579678429)
def q11EdgeS001G034082F04AtanRatio : Rat := ((26198999190000000000 : Rat) / 1384126673978579678429)
def q11EdgeS001G034082F04AtanDown : Rat := ((10405877145 : Rat) / 549755813888)
def q11EdgeS001G034082F04AtanUp : Rat := ((20811754291 : Rat) / 1099511627776)
def q11EdgeS001G034082F04AtanIndex : Nat := 0
theorem q11EdgeS001G034082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082F04AtanArgument = q11EdgeS001G034082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082F04AtanArgument = N3.frac (1384126673978579678429) (26198999190000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (0 : Int) * 26198999190000000000 ≤ (1384126673978579678429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384126673978579678429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082F04AtanMagnitude = N3.frac (1384126673978579678429) (26198999190000000000) := rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1384126673978579678429 : Int) * 26198999190000000000 = (1384126673978579678429 : Int) * 26198999190000000000 := rfl
  have hBridge11 : q11EdgeS001G034082F04AtanArgument = q11EdgeS001G034082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082F04AtanMagnitude = q11EdgeS001G034082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G034082F04AtanMagnitude = N3.frac (1384126673978579678429) (26198999190000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (1 : Int) * 26198999190000000000 < (1384126673978579678429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357927674788579678428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26198999190000000000 * (1384126673978579678429 : Int) = (26198999190000000000 : Int) * 1 * (1384126673978579678429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082F04AtanMagnitude) = N3.frac (26198999190000000000) (1384126673978579678429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082F04AtanReduced = N3.frac (26198999190000000000) (1384126673978579678429) := rfl
  have hInt14 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26198999190000000000 : Int) * 1384126673978579678429 = (26198999190000000000 : Int) * 1384126673978579678429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082F04AtanMagnitude) = q11EdgeS001G034082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082F04AtanIndex_exact : atIdx q11EdgeS001G034082F04AtanReduced = q11EdgeS001G034082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G034082F04AtanReduced = N3.frac (26198999190000000000) (1384126673978579678429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1384126673978579678429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384126673978579678428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26198999190000000000 : Int) * 8 < (1 : Int) * 1384126673978579678429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1174534680458579678428 rfl
  have hBridge13 : q11EdgeS001G034082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082F04AtanIndex]
theorem q11EdgeS001G034082F04AtanRatio_exact : (q11EdgeS001G034082F04AtanReduced - (q11EdgeS001G034082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082F04AtanReduced * ((q11EdgeS001G034082F04AtanIndex : Rat) / 4)) = q11EdgeS001G034082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G034082F04AtanReduced = N3.frac (26198999190000000000) (1384126673978579678429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26198999190000000000 : Int) * 1 - (0 : Int) * 1384126673978579678429) * (1384126673978579678429 : Int) = (26198999190000000000 : Int) * 1384126673978579678429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082F04AtanReduced - ((q11EdgeS001G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (26198999190000000000) (1384126673978579678429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26198999190000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1384126673978579678429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082F04AtanReduced * ((q11EdgeS001G034082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082F04AtanReduced * ((q11EdgeS001G034082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26198999190000000000 : Int) * 1 * (1384126673978579678429 : Int) = (26198999190000000000 : Int) * 1384126673978579678429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F04AtanReduced - ((q11EdgeS001G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F04AtanReduced * ((q11EdgeS001G034082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26198999190000000000) (1384126673978579678429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082F04AtanRatio = N3.frac (26198999190000000000) (1384126673978579678429) := rfl
  have hInt35 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1384126673978579678429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26198999190000000000 : Int) * 1384126673978579678429 = (26198999190000000000 : Int) * 1384126673978579678429 := rfl
  have hBridge38 : ((q11EdgeS001G034082F04AtanReduced - ((q11EdgeS001G034082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082F04AtanReduced * ((q11EdgeS001G034082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082F04AtanDown_exact : rdn q11EdgeS001G034082F04AtanRatio = q11EdgeS001G034082F04AtanDown := by
  have hBridge1 : q11EdgeS001G034082F04AtanRatio = N3.frac (26198999190000000000) (1384126673978579678429) := rfl
  have hInt2 : 0 < (1384126673978579678429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20811754290 : Int) * 1384126673978579678429 ≤ (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421868510788438789590 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 < ((20811754290 : Int)+1) * 1384126673978579678429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962258163190140888838 rfl
  have hBridge5 : (rdn q11EdgeS001G034082F04AtanRatio) = N3.frac (20811754290) 1099511627776 := root129_rdn_cert (20811754290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20811754290 : Int) * 549755813888 = (10405877145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082F04AtanRatio) = q11EdgeS001G034082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082F04AtanUp_exact : rup q11EdgeS001G034082F04AtanRatio = q11EdgeS001G034082F04AtanUp := by
  have hBridge1 : q11EdgeS001G034082F04AtanRatio = N3.frac (26198999190000000000) (1384126673978579678429) := rfl
  have hInt2 : 0 < (1384126673978579678429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20811754291 : Int)-1) * 1384126673978579678429 < (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421868510788438789589 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 ≤ (20811754291 : Int) * 1384126673978579678429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 962258163190140888839 rfl
  have hBridge5 : (rup q11EdgeS001G034082F04AtanRatio) = N3.frac (20811754291) 1099511627776 := root129_rup_cert (20811754291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082F04AtanUp = N3.frac (20811754291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20811754291 : Int) * 1099511627776 = (20811754291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082F04AtanRatio) = q11EdgeS001G034082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082F04AtanH0 : Rat := ((194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G034082F04AtanH1 : Rat := ((642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G034082F04AtanH2 : Rat := ((2125194025729323953275461966368946833324466244478079632720498355443469293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G034082F04AtanH3 : Rat := ((1004502465970439752542959937989641257438090584871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G034082F04AtanH4 : Rat := ((3323571463427818730282759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G034082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082F04AtanP1 : Rat := ((108282279156833351025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G034082F04AtanP2 : Rat := ((11725051979398386368984671943730868550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G034082F04AtanP3 : Rat := ((1269615351561597517827553391860086437106714229903303608140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G034082F04AtanP4 : Rat := ((137476843919594018209299415688007585069427496893258562521177194067042688187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G034082F04AtanP5 : Rat := ((14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G034082F04AtanP6 : Rat := ((1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G034082F04AtanH6_exact : hsum (-q11EdgeS001G034082F04AtanDown ^ 2) 6 0 = q11EdgeS001G034082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge8 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (-108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082F04AtanH5_exact : hsum (-q11EdgeS001G034082F04AtanDown ^ 2) 5 1 = q11EdgeS001G034082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge8 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (-108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-108282279156833351025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH6)) = q11EdgeS001G034082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F04AtanDown ^ 2) 5 0 q11EdgeS001G034082F04AtanH6 q11EdgeS001G034082F04AtanH5 q11EdgeS001G034082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7385d7d82f6bcbb6 : q11EdgeS001G034082F04AtanH4 = N3.frac (3323571463427818730282759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanH4_exact : hsum (-q11EdgeS001G034082F04AtanDown ^ 2) 4 2 = q11EdgeS001G034082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge8 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (-108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F04AtanH4 = N3.frac (3323571463427818730282759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7385d7d82f6bcbb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-108282279156833351025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-108282279156833351025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH5) = N3.frac (-108282279156833351025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-108282279156833351025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323571463427818730282759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH5)) = N3.frac (3323571463427818730282759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323571463427818730282759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323571463427818730282759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH5)) = q11EdgeS001G034082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F04AtanDown ^ 2) 4 1 q11EdgeS001G034082F04AtanH5 q11EdgeS001G034082F04AtanH4 q11EdgeS001G034082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8fb1bfee35d43714 : q11EdgeS001G034082F04AtanH3 = N3.frac (1004502465970439752542959937989641257438090584871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanH3_exact : hsum (-q11EdgeS001G034082F04AtanDown ^ 2) 3 3 = q11EdgeS001G034082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge8 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (-108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F04AtanH3 = N3.frac (1004502465970439752542959937989641257438090584871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8fb1bfee35d43714
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F04AtanH4 = N3.frac (3323571463427818730282759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7385d7d82f6bcbb6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-108282279156833351025 : Int) * (3323571463427818730282759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-39987099222286246010483500400474082194719775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH4) = N3.frac (-39987099222286246010483500400474082194719775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-39987099222286246010483500400474082194719775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004502465970439752542959937989641257438090584871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH4)) = N3.frac (1004502465970439752542959937989641257438090584871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004502465970439752542959937989641257438090584871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004502465970439752542959937989641257438090584871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH4)) = q11EdgeS001G034082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F04AtanDown ^ 2) 3 2 q11EdgeS001G034082F04AtanH4 q11EdgeS001G034082F04AtanH3 q11EdgeS001G034082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9af80aebf15898db : q11EdgeS001G034082F04AtanH2 = N3.frac (2125194025729323953275461966368946833324466244478079632720498355443469293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanH2_exact : hsum (-q11EdgeS001G034082F04AtanDown ^ 2) 2 4 = q11EdgeS001G034082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge8 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (-108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F04AtanH2 = N3.frac (2125194025729323953275461966368946833324466244478079632720498355443469293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9af80aebf15898db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F04AtanH3 = N3.frac (1004502465970439752542959937989641257438090584871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8fb1bfee35d43714
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-108282279156833351025 : Int) * (1004502465970439752542959937989641257438090584871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-108769816433938650888567842475401206095063790079885253911821097342775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH3) = N3.frac (-108769816433938650888567842475401206095063790079885253911821097342775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-108769816433938650888567842475401206095063790079885253911821097342775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125194025729323953275461966368946833324466244478079632720498355443469293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH3)) = N3.frac (2125194025729323953275461966368946833324466244478079632720498355443469293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125194025729323953275461966368946833324466244478079632720498355443469293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125194025729323953275461966368946833324466244478079632720498355443469293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH3)) = q11EdgeS001G034082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F04AtanDown ^ 2) 2 3 q11EdgeS001G034082F04AtanH3 q11EdgeS001G034082F04AtanH2 q11EdgeS001G034082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27492afe86933271 : q11EdgeS001G034082F04AtanH1 = N3.frac (642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanH1_exact : hsum (-q11EdgeS001G034082F04AtanDown ^ 2) 1 5 = q11EdgeS001G034082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge8 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (-108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F04AtanH1 = N3.frac (642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27492afe86933271
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F04AtanH2 = N3.frac (2125194025729323953275461966368946833324466244478079632720498355443469293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9af80aebf15898db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-108282279156833351025 : Int) * (2125194025729323953275461966368946833324466244478079632720498355443469293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-46024170551291427084679296339248428606556826956199162083090532579905581000951917234575515065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH2) = N3.frac (-46024170551291427084679296339248428606556826956199162083090532579905581000951917234575515065) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-46024170551291427084679296339248428606556826956199162083090532579905581000951917234575515065 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH2)) = N3.frac (642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH2)) = q11EdgeS001G034082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F04AtanDown ^ 2) 1 4 q11EdgeS001G034082F04AtanH2 q11EdgeS001G034082F04AtanH1 q11EdgeS001G034082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a53bb872727626c : q11EdgeS001G034082F04AtanH0 = N3.frac (194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanH0_exact : hsum (-q11EdgeS001G034082F04AtanDown ^ 2) 0 6 = q11EdgeS001G034082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge8 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (-108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082F04AtanH0 = N3.frac (194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a53bb872727626c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082F04AtanH1 = N3.frac (642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_27492afe86933271
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-108282279156833351025 : Int) * (642326778136432361439123584669792851684525049134218368474384337005037310151955434684890338666197 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-23184202500026176698069471131148791920394430791705007137780110284918462289852161476799665171316499390209934800933975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH1) = N3.frac (-23184202500026176698069471131148791920394430791705007137780110284918462289852161476799665171316499390209934800933975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-23184202500026176698069471131148791920394430791705007137780110284918462289852161476799665171316499390209934800933975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH1)) = N3.frac (194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082F04AtanDown ^ 2)) * q11EdgeS001G034082F04AtanH1)) = q11EdgeS001G034082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082F04AtanDown ^ 2) 0 5 q11EdgeS001G034082F04AtanH1 q11EdgeS001G034082F04AtanH0 q11EdgeS001G034082F04AtanH1_exact hBridge33
theorem q11EdgeS001G034082F04AtanP0_exact : (q11EdgeS001G034082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_375626639f6d335c : q11EdgeS001G034082F04AtanP1 = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanP1_exact : (q11EdgeS001G034082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G034082F04AtanP1 = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_375626639f6d335c
  have hBridge2 : q11EdgeS001G034082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge10 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (108282279156833351025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F04AtanP0 * (q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108282279156833351025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (108282279156833351025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F04AtanP0 * (q11EdgeS001G034082F04AtanDown ^ 2)) = q11EdgeS001G034082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04AtanDown ^ 2) 0 q11EdgeS001G034082F04AtanP0 q11EdgeS001G034082F04AtanP1 q11EdgeS001G034082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bfc0594f11bcbb22 : q11EdgeS001G034082F04AtanP2 = N3.frac (11725051979398386368984671943730868550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanP2_exact : (q11EdgeS001G034082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G034082F04AtanP2 = N3.frac (11725051979398386368984671943730868550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfc0594f11bcbb22
  have hBridge2 : q11EdgeS001G034082F04AtanP1 = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_375626639f6d335c
  have hBridge3 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge10 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108282279156833351025 : Int) * (108282279156833351025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11725051979398386368984671943730868550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F04AtanP1 * (q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (11725051979398386368984671943730868550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11725051979398386368984671943730868550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11725051979398386368984671943730868550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F04AtanP1 * (q11EdgeS001G034082F04AtanDown ^ 2)) = q11EdgeS001G034082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04AtanDown ^ 2) 1 q11EdgeS001G034082F04AtanP1 q11EdgeS001G034082F04AtanP2 q11EdgeS001G034082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c61cb3ecbb62f10d : q11EdgeS001G034082F04AtanP3 = N3.frac (1269615351561597517827553391860086437106714229903303608140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanP3_exact : (q11EdgeS001G034082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G034082F04AtanP3 = N3.frac (1269615351561597517827553391860086437106714229903303608140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c61cb3ecbb62f10d
  have hBridge2 : q11EdgeS001G034082F04AtanP2 = N3.frac (11725051979398386368984671943730868550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfc0594f11bcbb22
  have hBridge3 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge10 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11725051979398386368984671943730868550625 : Int) * (108282279156833351025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1269615351561597517827553391860086437106714229903303608140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F04AtanP2 * (q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (1269615351561597517827553391860086437106714229903303608140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1269615351561597517827553391860086437106714229903303608140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1269615351561597517827553391860086437106714229903303608140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F04AtanP2 * (q11EdgeS001G034082F04AtanDown ^ 2)) = q11EdgeS001G034082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04AtanDown ^ 2) 2 q11EdgeS001G034082F04AtanP2 q11EdgeS001G034082F04AtanP3 q11EdgeS001G034082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec28420b66542cf4 : q11EdgeS001G034082F04AtanP4 = N3.frac (137476843919594018209299415688007585069427496893258562521177194067042688187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanP4_exact : (q11EdgeS001G034082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G034082F04AtanP4 = N3.frac (137476843919594018209299415688007585069427496893258562521177194067042688187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec28420b66542cf4
  have hBridge2 : q11EdgeS001G034082F04AtanP3 = N3.frac (1269615351561597517827553391860086437106714229903303608140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c61cb3ecbb62f10d
  have hBridge3 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge10 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1269615351561597517827553391860086437106714229903303608140625 : Int) * (108282279156833351025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (137476843919594018209299415688007585069427496893258562521177194067042688187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F04AtanP3 * (q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (137476843919594018209299415688007585069427496893258562521177194067042688187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137476843919594018209299415688007585069427496893258562521177194067042688187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (137476843919594018209299415688007585069427496893258562521177194067042688187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F04AtanP3 * (q11EdgeS001G034082F04AtanDown ^ 2)) = q11EdgeS001G034082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04AtanDown ^ 2) 3 q11EdgeS001G034082F04AtanP3 q11EdgeS001G034082F04AtanP4 q11EdgeS001G034082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac192833dacaa293 : q11EdgeS001G034082F04AtanP5 = N3.frac (14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanP5_exact : (q11EdgeS001G034082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G034082F04AtanP5 = N3.frac (14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac192833dacaa293
  have hBridge2 : q11EdgeS001G034082F04AtanP4 = N3.frac (137476843919594018209299415688007585069427496893258562521177194067042688187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec28420b66542cf4
  have hBridge3 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge10 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137476843919594018209299415688007585069427496893258562521177194067042688187890625 : Int) * (108282279156833351025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F04AtanP4 * (q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F04AtanP4 * (q11EdgeS001G034082F04AtanDown ^ 2)) = q11EdgeS001G034082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04AtanDown ^ 2) 4 q11EdgeS001G034082F04AtanP4 q11EdgeS001G034082F04AtanP5 q11EdgeS001G034082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0e8d7f3b02bba72b : q11EdgeS001G034082F04AtanP6 = N3.frac (1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanP6_exact : (q11EdgeS001G034082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G034082F04AtanP6 = N3.frac (1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0e8d7f3b02bba72b
  have hBridge2 : q11EdgeS001G034082F04AtanP5 = N3.frac (14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac192833dacaa293
  have hBridge3 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10405877145 : Int) * (10405877145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (108282279156833351025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082F04AtanDown ^ 2) = (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanDown) := pow_two q11EdgeS001G034082F04AtanDown
  have hBridge10 : (q11EdgeS001G034082F04AtanDown ^ 2) = N3.frac (108282279156833351025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14886305990901887166721265257375111460528668060923528502104569428375352940612230377965446544931640625 : Int) * (108282279156833351025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082F04AtanP5 * (q11EdgeS001G034082F04AtanDown ^ 2)) = N3.frac (1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082F04AtanP5 * (q11EdgeS001G034082F04AtanDown ^ 2)) = q11EdgeS001G034082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082F04AtanDown ^ 2) 5 q11EdgeS001G034082F04AtanP5 q11EdgeS001G034082F04AtanP6 q11EdgeS001G034082F04AtanP5_exact hBridge19
def q11EdgeS001G034082F04AtanSeries : QI := ⟨((7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Rat) / (1001 * 2 ^ 507)), ((7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G034082F04AtanShifted : QI := ⟨((7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Rat) / (1001 * 2 ^ 507)), ((7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G034082F04AtanPositive : QI := ⟨((62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G034082F04AtanValue : QI := ⟨((426574889201 : Rat) / 274877906944), ((853149778403 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_684490cd55aa6992 : q11EdgeS001G034082F04AtanSeries.lo = N3.frac (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa187160f46bdf62 : q11EdgeS001G034082F04AtanSeries.hi = N3.frac (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanSeries_exact : atser q11EdgeS001G034082F04AtanRatio = q11EdgeS001G034082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082F04AtanRatio q11EdgeS001G034082F04AtanDown q11EdgeS001G034082F04AtanUp q11EdgeS001G034082F04AtanH0 q11EdgeS001G034082F04AtanP6 q11EdgeS001G034082F04AtanSeries
    q11EdgeS001G034082F04AtanDown_exact q11EdgeS001G034082F04AtanUp_exact q11EdgeS001G034082F04AtanH0_exact q11EdgeS001G034082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F04AtanDown = N3.frac (10405877145) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G034082F04AtanUp = N3.frac (20811754291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082F04AtanH0 = N3.frac (194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a53bb872727626c
  have hBridge7 : q11EdgeS001G034082F04AtanP6 = N3.frac (1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0e8d7f3b02bba72b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10405877145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10405877145 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (10405877145 : Int) * (194149902333331967381413040142376580039512560694062016172511409785837998427648401731572704438901547778504852801431055273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (2020300031394401291072131452222524000216426952266765271302156856342180972510812439674350830026605664933469170038000641358542435585 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanH0) = N3.frac (2020300031394401291072131452222524000216426952266765271302156856342180972510812439674350830026605664933469170038000641358542435585) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10405877145 : Int) * (1611923140920878860750107686185437519267110548258903541003864905270368872255719283792433840413497249386121803769775390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (16773474171605187590393183127965876513567122804315743900091688174420521493525213890751456223883388376907410158034080579088134765625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanP6) = N3.frac (16773474171605187590393183127965876513567122804315743900091688174420521493525213890751456223883388376907410158034080579088134765625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16773474171605187590393183127965876513567122804315743900091688174420521493525213890751456223883388376907410158034080579088134765625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (16773474171605187590393183127965876513567122804315743900091688174420521493525213890751456223883388376907410158034080579088134765625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanP6) / (13 : Rat)) = N3.frac (16773474171605187590393183127965876513567122804315743900091688174420521493525213890751456223883388376907410158034080579088134765625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2020300031394401291072131452222524000216426952266765271302156856342180972510812439674350830026605664933469170038000641358542435585 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (16773474171605187590393183127965876513567122804315743900091688174420521493525213890751456223883388376907410158034080579088134765625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanH0) - ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanP6) / (13 : Rat))) = N3.frac (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2020300031394401291072131452222524000216426952266765271302156856342180972510812439674350830026605664933469170038000641358542435585 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (16773474171605187590393183127965876513567122804315743900091688174420521493525213890751456223883388376907410158034080579088134765625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (7937776831793047309782509313721033719198148344571763125442783862858589727798656544903397434732285924992282283274023036623633801135069475631931950667390245 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanH0) + ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanP6) / (13 : Rat))) = N3.frac (7937776831793047309782509313721033719198148344571763125442783862858589727798656544903397434732285924992282283274023036623633801135069475631931950667390245) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20811754291 : Int) * 549755813888 - (10405877145 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G034082F04AtanUp - q11EdgeS001G034082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((7937776831793047309782509313721033719198148344571763125442783862858589727798656544903397434732285924992282283274023036623633801135069475631931950667390245 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanH0) + ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F04AtanUp - q11EdgeS001G034082F04AtanDown)) = N3.frac (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082F04AtanSeries.lo = N3.frac (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_684490cd55aa6992
  have hBridge52 : q11EdgeS001G034082F04AtanSeries.hi = N3.frac (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa187160f46bdf62
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanH0) - ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanP6) / (13 : Rat))) = q11EdgeS001G034082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanH0) + ((q11EdgeS001G034082F04AtanDown * q11EdgeS001G034082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G034082F04AtanUp - q11EdgeS001G034082F04AtanDown)) = q11EdgeS001G034082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6d4415518b561d04 : q11EdgeS001G034082F04AtanShifted.lo = N3.frac (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_956407b36ee1225f : q11EdgeS001G034082F04AtanShifted.hi = N3.frac (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanShifted_exact : atanS q11EdgeS001G034082F04AtanReduced = q11EdgeS001G034082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082F04AtanReduced q11EdgeS001G034082F04AtanRatio q11EdgeS001G034082F04AtanIndex q11EdgeS001G034082F04AtanSeries q11EdgeS001G034082F04AtanShifted
    q11EdgeS001G034082F04AtanIndex_exact q11EdgeS001G034082F04AtanRatio_exact q11EdgeS001G034082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F04AtanSeries.lo = N3.frac (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_684490cd55aa6992
  have hBridge5 : q11EdgeS001G034082F04AtanSeries.hi = N3.frac (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa187160f46bdf62
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082F04AtanSeries.lo) = N3.frac (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082F04AtanSeries.hi) = N3.frac (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082F04AtanShifted.lo = N3.frac (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d4415518b561d04
  have hBridge17 : q11EdgeS001G034082F04AtanShifted.hi = N3.frac (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_956407b36ee1225f
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082F04AtanSeries.lo) = q11EdgeS001G034082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082F04AtanSeries.hi) = q11EdgeS001G034082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2f33ef80e01fc152 : q11EdgeS001G034082F04AtanPositive.lo = N3.frac (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0ef3b0525b9958b : q11EdgeS001G034082F04AtanPositive.hi = N3.frac (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082F04AtanPositive_exact : atanP q11EdgeS001G034082F04AtanMagnitude = q11EdgeS001G034082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082F04AtanMagnitude q11EdgeS001G034082F04AtanReduced q11EdgeS001G034082F04AtanShifted q11EdgeS001G034082F04AtanPositive
    q11EdgeS001G034082F04AtanReduced_exact q11EdgeS001G034082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F04AtanMagnitude = N3.frac (1384126673978579678429) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (1 : Int) * 26198999190000000000 < (1384126673978579678429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357927674788579678428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082F04AtanShifted.lo = N3.frac (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d4415518b561d04
  have hBridge24 : q11EdgeS001G034082F04AtanShifted.hi = N3.frac (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_956407b36ee1225f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (7937776832174501203687087954298789923668724452000272249076528506658640523280223575000881002327552820642496573207004818612467789113382881839813734553083173 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F04AtanShifted.hi) = N3.frac (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (7937776831793047309779926198698606520309227794370056380459694525946725103238042424924536674422283042053106559015544994813590059970732227222752377913483995 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F04AtanShifted.lo) = N3.frac (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082F04AtanPositive.lo = N3.frac (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f33ef80e01fc152
  have hBridge46 : q11EdgeS001G034082F04AtanPositive.hi = N3.frac (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0ef3b0525b9958b
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082F04AtanShifted.hi) = q11EdgeS001G034082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082F04AtanShifted.lo) = q11EdgeS001G034082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082F04AtanValue_exact : atanI q11EdgeS001G034082F04AtanArgument = q11EdgeS001G034082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082F04AtanArgument q11EdgeS001G034082F04AtanMagnitude q11EdgeS001G034082F04AtanPositive q11EdgeS001G034082F04AtanValue
    q11EdgeS001G034082F04AtanMagnitude_exact q11EdgeS001G034082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F04AtanArgument = N3.frac (1384126673978579678429) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (0 : Int) * 26198999190000000000 ≤ (1384126673978579678429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384126673978579678429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082F04AtanPositive.lo = N3.frac (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f33ef80e01fc152
  have hBridge10 : q11EdgeS001G034082F04AtanPositive.hi = N3.frac (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0ef3b0525b9958b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1706299556804 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16702183189123956091777689834887342975415734479983308524521653982915730971092701538519604263066004576215277669702647704752305129133454189616613273482931749133473697234944 rfl
  have hInt13 : (62072239886350808707765962570453780446168224337880566369984770023221569344857126987169002888893796990657454578575424075672430134409490908386021105613154063158375840202219 : Int) * 1099511627776 < ((1706299556804 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23296156636364789170468439151006538266879903802354433837206552309372232044057191398957853774265905351861352833369711073082490693650130752355821493569868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G034082F04AtanPositive.lo) = N3.frac (1706299556804) 1099511627776 := root129_rdn_cert (1706299556804 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1706299556806 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16702183409288013982857042475402464856421407198296648512881548912966235642819410849395481222738747409888777091636245744757829432568933677223536808087303023354471207927807 rfl
  have hInt17 : (62072239886387186986117195739498539026468054441278493557856026235559916250258047562514371415660951730555164250181404668689628866257457172968503090693220285941052955443733 : Int) * 1099511627776 ≤ (1706299556806 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23296156416200731279389086510491416385874231084041093848846657379321727372330482088081976814593162518187853411436113033076966390214651264748897958965496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G034082F04AtanPositive.hi) = N3.frac (1706299556806) 1099511627776 := root129_rup_cert (1706299556806 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082F04AtanValue.lo = N3.frac (426574889201) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G034082F04AtanValue.hi = N3.frac (853149778403) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706299556804 : Int) * 274877906944 = (426574889201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082F04AtanPositive.lo) = q11EdgeS001G034082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706299556806 : Int) * 549755813888 = (853149778403 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082F04AtanPositive.hi) = q11EdgeS001G034082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082F04 : EV := ⟨⟨((910892287849 : Rat) / 137438953472), ((7287138303031 : Rat) / 1099511627776)⟩, ⟨((2123618254713 : Rat) / 1099511627776), ((4247236509495 : Rat) / 2199023255552)⟩, ⟨((426574889201 : Rat) / 274877906944), ((853149778403 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G034082F04AtU_exact : edge q11EdgeS001G034082F04U q11EdgeS001G034082Y = q11EdgeS001G034082F04 := by
  refine q11Edge082_exact q11EdgeS001G034082F04U q11EdgeS001G034082Y q11EdgeS001G034082F04LogArgument q11EdgeS001G034082F04AtanArgument q11EdgeS001G034082F04LogValue q11EdgeS001G034082F04AtanValue q11EdgeS001G034082F04
    q11EdgeS001G034082F04LogArgument_exact q11EdgeS001G034082F04AtanArgument_exact q11EdgeS001G034082F04LogValue_exact q11EdgeS001G034082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082F04U = N3.frac (1384126673978579678429) (200654437900266605000) := rfl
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
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (1384126673978579678429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384126673978579678429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082F04LogValue.lo = N3.frac (2123618254713) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G034082F04LogValue.hi = N3.frac (4247236509495) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2123618254713 : Int) * (1099511627776 : Int) = (2123618254713 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.lo) = N3.frac (2123618254713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247236509495 : Int) * (2199023255552 : Int) = (4247236509495 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.hi) = N3.frac (4247236509495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082F04AtanValue.lo = N3.frac (426574889201) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G034082F04AtanValue.hi = N3.frac (853149778403) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2123618254713 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024106626937 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024106626937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1384126673978579678429 : Int) * (1024106626937 : Int) * (220621887636200442407923220480000 : Int) = (1417493299341731924266017329241973 : Int) * 200654437900266605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.lo) - (1 : Rat))) = N3.frac (1417493299341731924266017329241973) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (426574889201 : Int) * (86180424857890797815595008 : Int) = (17462242463517716792484375 : Int) * 40130887580053321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082F04AtanValue.lo) = N3.frac (17462242463517716792484375) (86180424857890797815595008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220621887636200442407923220480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1417493299341731924266017329241973 : Int) * 86180424857890797815595008 + (17462242463517716792484375 : Int) * 220621887636200442407923220480000) * (220621887636200442407923220480000 : Int) = (1462196640048337279254777329241973 : Int) * 220621887636200442407923220480000 * 86180424857890797815595008 := rfl
  have hBridge57 : ((q11EdgeS001G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F04AtanValue.lo)) = N3.frac (1462196640048337279254777329241973) (220621887636200442407923220480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247236509495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048213253943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048213253943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1384126673978579678429 : Int) * (2048213253943 : Int) * (441243775272400884815846440960000 : Int) = (2834986598778968589036556656295547 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.hi) - (1 : Rat))) = N3.frac (2834986598778968589036556656295547) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (853149778403 : Int) * (172360849715781595631190016 : Int) = (34924484927076369521203125 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082F04AtanValue.hi) = N3.frac (34924484927076369521203125) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2834986598778968589036556656295547 : Int) * 172360849715781595631190016 + (34924484927076369521203125 : Int) * 441243775272400884815846440960000) * (441243775272400884815846440960000 : Int) = (2924393280192284095010836656295547 : Int) * 441243775272400884815846440960000 * 172360849715781595631190016 := rfl
  have hBridge77 : ((q11EdgeS001G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F04AtanValue.hi)) = N3.frac (2924393280192284095010836656295547) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220621887636200442407923220480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7287138302792 : Int) * 220621887636200442407923220480000 ≤ (1462196640048337279254777329241973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116252607690138877189601831682048 rfl
  have hInt80 : (1462196640048337279254777329241973 : Int) * 1099511627776 < ((7287138302792 : Int)+1) * 220621887636200442407923220480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104369279946061565218321388797951 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F04AtanValue.lo))) = N3.frac (7287138302792) 1099511627776 := root129_rdn_cert (7287138302792 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441243775272400884815846440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7287138303031 : Int)-1) * 441243775272400884815846440960000 < (2924393280192284095010836656295547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340283809982324492846436001513471 rfl
  have hInt84 : (2924393280192284095010836656295547 : Int) * 1099511627776 ≤ (7287138303031 : Int) * 441243775272400884815846440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100959965290076391969410439446528 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F04AtanValue.hi))) = N3.frac (7287138303031) 1099511627776 := root129_rup_cert (7287138303031 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082F04.g.lo = N3.frac (910892287849) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7287138302792 : Int) * 137438953472 = (910892287849 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F04AtanValue.lo))) = q11EdgeS001G034082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082F04.g.hi = N3.frac (7287138303031) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7287138303031 : Int) * 1099511627776 = (7287138303031 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082F04AtanValue.hi))) = q11EdgeS001G034082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082F04.l.lo = N3.frac (2123618254713) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2123618254713 : Int) * 1099511627776 = (2123618254713 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.lo) = q11EdgeS001G034082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082F04.l.hi = N3.frac (4247236509495) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247236509495 : Int) * 2199023255552 = (4247236509495 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082F04LogValue.hi) = q11EdgeS001G034082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082F04.a.lo = N3.frac (426574889201) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426574889201 : Int) * 274877906944 = (426574889201 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G034082F04AtanValue.lo = q11EdgeS001G034082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082F04.a.hi = N3.frac (853149778403) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853149778403 : Int) * 549755813888 = (853149778403 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G034082F04AtanValue.hi = q11EdgeS001G034082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082F04_exact : edge (q11EdgeS001G034082X + frequencyEdge 4) q11EdgeS001G034082Y = q11EdgeS001G034082F04 := by
  rw [q11EdgeS001G034082F04U_exact]
  exact q11EdgeS001G034082F04AtU_exact

end Li2Lean.P0.Q11Data
end
